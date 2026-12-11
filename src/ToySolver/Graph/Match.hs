{-# OPTIONS_GHC -Wall #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ScopedTypeVariables #-}
--------------------------------------------------------------------------
-- |
-- Module      :  ToySolver.Graph.Match
-- Copyright   :  (c) Masahiro Sakai 2026
-- License     :  BSD-style
--
-- Maintainer  :  masahiro.sakai@gmail.com
-- Stability   :  provisional
-- Portability :  non-portable
--
-- This module provides functions for enumerating induced subgraph
-- isomorphisms and subgraph monomorphisms (non-induced subgraph
-- isomorphisms) of a /pattern/ graph into a /target/ graph, using the
-- VF3 algorithm. Both vertices and edges may carry labels, and
-- both directed and undirected graphs are supported.
--
-- Reference:
--
-- * V. Carletti, P. Foggia, A. Saggese, M. Vento,
--   "Introducing VF3: A New Algorithm for Subgraph Isomorphism",
--   GbRPR 2017, LNCS 10310, pp. 128-139.
--   <https://doi.org/10.1007/978-3-319-58961-9_12>
--
--------------------------------------------------------------------------
module ToySolver.Graph.Match
  (
  -- * The @Graph@ type
    Graph
  , Vertex
  , Edge
  , Bounds

  -- ** Constructions
  , graph
  , digraph

  -- ** Properties
  , isDirected
  , numVertices
  , vertices
  , vertexBounds
  , vertexLabel
  , edges
  , outEdges
  , inEdges
  , degree
  , outdegree
  , indegree
  , neighbors

  -- ** Matching
  , match
  , Mode (..)
  , Match
  ) where

import Control.Monad
import Control.Monad.ST
import Data.Array.IArray
import Data.Array.ST
import Data.Array.Unboxed
import Data.Array.Unsafe (unsafeFreeze)
import Data.Either
import Data.Hashable
import Data.HashMap.Strict (HashMap)
import qualified Data.HashMap.Strict as HashMap
import Data.HashSet (HashSet)
import qualified Data.HashSet as HashSet
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.IntSet (IntSet)
import qualified Data.IntSet as IntSet
import Data.List (foldl')
import Data.Maybe (isJust)
import qualified Data.Vector as V
import GHC.Stack (HasCallStack)

import qualified ToySolver.Internal.Data.IndexedPriorityQueue as PQ
import qualified ToySolver.Internal.Data.Vec as Vec

-- -------------------------------------------------------------------

-- | A directed or undirected graph with vertex labels (@vl@) and edge
-- labels (@el@), without multiple edges.
--
-- Self-loops are allowed.
data Graph vl el = Graph Bool (Array Vertex (vl, IntMap el, IntMap el))
  deriving (Show)

-- | Vertices are identified by integer indices.
type Vertex = Int

-- | An edge from the first vertex to the second.
type Edge el = (Vertex, Vertex, el)

-- | Inclusive lower and upper bounds of vertex indices.
type Bounds = (Vertex, Vertex)

mkTable :: forall vl el. HasCallStack => String -> Bounds -> [vl] -> [Edge el] -> Array Vertex (vl, IntMap el, IntMap el)
mkTable fname b labels edges
  | rangeSize b /= n = error $ fname ++ ": Vertex bounds are " ++ show b ++ " but there are " ++ show n ++ " vertex labels."
  | otherwise = array b $
      [ ( u
        , ( vl
          , IntMap.findWithDefault IntMap.empty u m1
          , IntMap.findWithDefault IntMap.empty u m2
          )
        )
      | (u, vl) <- zip (range b) labels
      ]
  where
    n = length labels
    m1, m2 :: IntMap (IntMap el)
    m1 = IntMap.unionsWith IntMap.union [IntMap.singleton v (IntMap.singleton u el) | (u,v,el) <- edges]
    m2 = IntMap.unionsWith IntMap.union [IntMap.singleton u (IntMap.singleton v el) | (u,v,el) <- edges]

-- | Build an undirected graph from the vertex bounds, a list of vertex
-- labels, and a list of edges.
--
-- The list of vertex labels must have one label for each vertex in the
-- bounds, in index order. Each edge @(u, v, l)@ is stored in both
-- directions. The graph has no multiple edges: if the same pair of
-- vertices is given more than once (also as @(u, v, _)@ and @(v, u, _)@),
-- which label is retained is unspecified.
graph :: forall vl el. HasCallStack => Bounds -> [vl] -> [Edge el] -> Graph vl el
graph b labels edges = Graph False $ mkTable "ToySolver.Graph.Match.graph" b labels edges'
  where
    edges' = concat [if u == v then [(u, v, el)] else [(u, v, el), (v, u, el)] | (u, v, el) <- edges]

-- | Build a directed graph from the vertex bounds, a list of vertex
-- labels, and a list of edges.
--
-- The list of vertex labels must have one label for each vertex in the
-- bounds, in index order. Each edge @(u, v, l)@ goes from @u@ to @v@.
-- If the same pair @(u, v)@ is given more than once, which label is
-- retained is unspecified.
digraph :: forall vl el. HasCallStack => Bounds -> [vl] -> [Edge el] -> Graph vl el
digraph b labels edges = Graph True $ mkTable "ToySolver.Graph.Match.digraph" b labels edges

-- | Return 'True' if the graph is directed (built by 'digraph'), or 'False'
-- if it is undirected (built by 'graph').
isDirected :: Graph vl el -> Bool
isDirected (Graph b _) = b

-- | Number of vertices of the graph.
numVertices :: Graph vl el -> Int
numVertices = rangeSize . vertexBounds

-- | The list of vertices of the graph.
vertices :: Graph vl el -> [Vertex]
vertices (Graph _ table) = indices table

-- | The bounds of vertex indices of the graph.
vertexBounds :: Graph vl el -> Bounds
vertexBounds (Graph _ table) = bounds table

-- | The label of the given vertex.
vertexLabel :: Graph vl el -> Vertex -> vl
vertexLabel (Graph _ table) v | (x, _, _) <- table ! v = x

-- | The list of edges of the graph.
--
-- In an undirected graph, each edge is returned only once, with the
-- smaller vertex first.
edges :: Graph vl el -> [Edge el]
edges (Graph isDirected table)
  | isDirected = [(u, v, vl) | (u, (_, _, outEdges)) <- assocs table, (v, vl) <- IntMap.toList outEdges]
  | otherwise  = [(u, v, vl) | (u, (_, _, outEdges)) <- assocs table, (v, vl) <- IntMap.toList outEdges, u <= v]

-- | The edges going out of a vertex, as a map from target vertices to edge labels.
--
-- In an undirected graph, this contains all edges incident to the vertex.
outEdges :: Graph vl el -> Vertex -> IntMap el
outEdges (Graph _ table) v | (_, _, xs) <- table ! v = xs

-- | The edges coming into a vertex, as a map from source vertices to edge labels.
--
-- In an undirected graph, this contains all edges incident to the vertex.
inEdges :: Graph vl el -> Vertex -> IntMap el
inEdges (Graph _ table) v | (_, xs, _) <- table ! v = xs

-- | The number of edges incident to a vertex.
--
-- A self-loop contributes two to the degree, in both directed and
-- undirected graphs (so that the handshake lemma holds).
degree :: Graph vl el -> Vertex -> Int
degree (Graph isDirected table) v
  | isDirected =
      case table ! v of
        (_, inEdges, outEdges) -> IntMap.size inEdges + IntMap.size outEdges
  | otherwise =
      case table ! v of
        (_, _, outEdges) -> IntMap.size outEdges + (if IntMap.member v outEdges then 1 else 0)

-- | The number of edges going out of a vertex.
--
-- Note that in an undirected graph a self-loop is counted only once,
-- unlike in 'degree'.
outdegree :: Graph vl el -> Vertex -> Int
outdegree g = IntMap.size . outEdges g

-- | The number of edges coming into a vertex.
--
-- Note that in an undirected graph a self-loop is counted only once,
-- unlike in 'degree'.
indegree :: Graph vl el -> Vertex -> Int
indegree g = IntMap.size . inEdges g

-- | Set of adjacent vertices, ignoring direction.
--
-- A vertex with a self-loop is a neighbor of itself.
neighbors :: Graph vl el -> Vertex -> IntSet
neighbors g u = IntMap.keysSet (inEdges g u) `IntSet.union` IntMap.keysSet (outEdges g u)

-- -------------------------------------------------------------------

-- | Calculate the exploration order N_G1 (Sect. 2.2)
--
-- 1. d_M(u): Number of edges to nodes already in the order (larger = higher priority)
-- 2. P_f(u) = P_l(λ(u)) × Σ_{d' ≥ d(u)} P_d(d') (Eq. (1), smaller (rarer) = higher priority)
-- 3. Degree (larger = higher priority)
--
-- Remaining ties are decisively broken by node number (random in the paper).
nodeExplorationSequence :: forall vl el. Hashable vl => Graph vl el -> Graph vl el -> [Vertex]
nodeExplorationSequence g1 g2 = runST body
  where
    labelFreq :: HashMap vl Int
    labelFreq = HashMap.fromListWith (+) [(vertexLabel g2 u, 1) | u <- vertices g2]

    degFreq :: IntMap Int
    degFreq = IntMap.fromListWith (+) [(degree g2 u, 1) | u <- vertices g2]

    maxDeg :: Int
    maxDeg =
       case IntMap.lookupMax degFreq of
         Nothing -> 0
         Just (d, _) -> d

    n2 :: Int
    n2 = max (numVertices g2) 1

    -- Probability of degree d or higher (cumulative)
    tailProb :: UArray Int Double
    tailProb = array (0, maxDeg) (f maxDeg 0)
      where
        f :: Int -> Int -> [(Int, Double)]
        f !d !acc
          | d < 0 = []
          | otherwise =
              case IntMap.lookup d degFreq of
                Nothing -> (d, fromIntegral acc / fromIntegral n2) : f (d - 1) acc
                Just n -> (d, fromIntegral (acc + n) / fromIntegral n2) : f (d - 1) (acc + n)

    deg1 :: UArray Vertex Int
    deg1 = array (vertexBounds g1) [(u, degree g1 u) | u <- vertices g1]

    p_f :: Vertex -> Double
    p_f u = p_l * p_d
      where
        p_l = fromIntegral (HashMap.findWithDefault 0 (vertexLabel g1 u) labelFreq) / fromIntegral n2
        p_d = if d <= maxDeg then tailProb ! d else 0
        d = deg1 ! u

    p_f_table :: UArray Vertex Double
    p_f_table = array (vertexBounds g1) [(u, p_f u) | u <- vertices g1]

    body :: ST s [Vertex]
    body = do
      -- node mapping degree: dM (u) = the number of edges connecting u to all the nodes that are already inside result.
      (dM :: STUArray s Vertex Int) <- newArray (vertexBounds g1) 0

      let key :: Vertex -> ST s (Int, Double, Int, Vertex)
          key u = do
            dM_u <- readArray dM u
            return $! (- dM_u, p_f_table ! u, - deg1 ! u, u)
          lt :: Vertex -> Vertex -> ST s Bool
          lt u v = do
            k1 <- key u
            k2 <- key v
            return $! k1 < k2
      q <- PQ.newPriorityQueueBy lt
      PQ.resizeHeapCapacity q (snd (vertexBounds g1) - fst (vertexBounds g1) + 1)
      PQ.resizeTableCapacity q (snd (vertexBounds g1) + 1)
      forM_ (vertices g1) $ \u -> PQ.enqueue q u

      (result :: Vec.UVec s Vertex) <- Vec.new
      Vec.resizeCapacity result (snd (vertexBounds g1) - fst (vertexBounds g1) + 1)
      let loop = do
            r <- PQ.dequeue q
            case r of
              Nothing -> pure ()
              Just u -> do
                Vec.push result u
                forM_ (IntSet.toList (neighbors g1 u)) $ \v -> do
                  when (v /= u) $ do
                    modifyArray dM v (+ 1)
                    PQ.update q v
                loop
      loop
      Vec.getElems result

type Class = Int

-- Precomputed information regarding u_n = N_G1[k] added at level k (= number of state mappings is k).
data Level el
  = Level
  { lvVertex :: Int
  , lvClass :: Int
  , lvCoreIn :: V.Vector (Vertex, el)
  , lvCoreOut :: V.Vector (Vertex, el)
  , lvIndegree :: Int
  , lvOutdegree :: Int
  , lvLa1In :: IntMap Int
  , lvLa1Out :: IntMap Int
  , lvLa2In :: IntMap Int
  , lvLa2Out :: IntMap Int
  , lvParent :: Maybe (Vertex, Bool)
  , lvSelfLoop :: Maybe el
  } deriving (Show)

preprocessGraph
  :: forall vl el. Hashable vl
  => Graph vl el
  -> [Vertex]
  -> UArray Vertex Int
  -> (Array Int (Level el), Array Vertex (Maybe Vertex))
preprocessGraph g1 order class1 = (levels, parent)
  where
    pos :: UArray Vertex Int
    pos = array (vertexBounds g1) [(u, i) | (i, u) <- zip [0..] order]

    -- parent tree and interval representations of T1.
    -- u belongs to T1 at level k  ⇔  tEnter[u] ≤ k ≤ pos[u]
    -- (k ≤ pos[u]: not yet handled; tEnter[u] ≤ k: adjacent to handled vertices)
    tEnter :: UArray Vertex Int
    parent :: Array Vertex (Maybe Vertex)
    (tEnter, parent) = runST build
      where
        build :: forall s. ST s (UArray Vertex Int, Array Vertex (Maybe Vertex))
        build = do
          (tEnter' :: STUArray s Vertex Int) <- newArray (vertexBounds g1) (numVertices g1 + 1)
          (parent' :: STArray s Vertex (Maybe Vertex)) <- newArray (vertexBounds g1) Nothing
          forM_ (zip [0..] order) $ \(i, u) -> do
            forM_ (IntSet.toList (neighbors g1 u)) $ \w -> do
              when (w /= u && pos ! w > i) $ do
                tEnter_w <- readArray tEnter' w
                when (tEnter_w > numVertices g1) $ do
                  writeArray tEnter' w (i + 1)  -- Enter T1 from level i+1
                  writeArray parent' w (Just u)
          (,) <$> unsafeFreeze tEnter' <*> unsafeFreeze parent'

    levels :: Array Int (Level el)
    levels = listArray (0, numVertices g1 - 1) $
      [ Level
        { lvVertex = u
        , lvClass = class1 ! u
        , lvParent = fmap (\p -> (p, u `IntMap.member` outEdges g1 p)) (parent ! u)
        , lvOutdegree = outdegree g1 u
        , lvIndegree  = indegree g1 u
        , lvSelfLoop  = IntMap.lookup u (outEdges g1 u)
        -- "Already handled neighborhood" used in core rules (pos < k in level k states)
        , lvCoreOut = V.fromList [(w, lab) | (w, lab) <- IntMap.toList (outEdges g1 u), w /= u, pos ! w < k]
        , lvCoreIn  = V.fromList [(w, lab) | (w, lab) <- IntMap.toList (inEdges g1 u), w /= u, pos ! w < k]
        -- Counts for lookahead rules: for state s_c at level k
        --   T1  : tEnter[w] ≤ k ≤ pos[w] (and w ≠ u)
        --   V1~ : k < tEnter[w] (i.e., unhandled and non-adjacent)
        , lvLa1Out = IntMap.fromList (lefts la12Out)
        , lvLa2Out = IntMap.fromList (rights la12Out)
        , lvLa1In  = IntMap.fromList (lefts la12In)
        , lvLa2In  = IntMap.fromList (rights la12In)
        }
      | (k, u) <- zip [0..] order
      , let la12Out =
              [ (if tEnter ! w <= k then Left else Right) (class1 ! w, 1)
              | w <- IntMap.keys (outEdges g1 u), not (w == u || pos ! w < k)
              ]
      , let la12In =
              [ (if tEnter ! w <= k then Left else Right) (class1 ! w, 1)
              | w <- IntMap.keys (inEdges g1 u), not (w == u || pos ! w < k)
              ]
      ]

-- | Kind of subgraph matching.
--
-- In the following, @P@ is the pattern graph and @T@ is the target graph.
-- In both modes, a match is an injective mapping @f@ from the vertices of
-- @P@ to the vertices of @T@ such that
--
-- * the label of each vertex @u@ of @P@ is equal to the label of @f(u)@, and
--
-- * for each edge @(u, v)@ of @P@ (including self-loops, @u = v@),
--   @(f(u), f(v))@ is an edge of @T@ with the same label.
--
-- (For undirected graphs, edges are unordered pairs.)
-- The modes differ in how edges of @T@ that are not images of edges of @P@
-- are treated.
data Mode
  = Induced
    -- ^ Induced subgraph isomorphism.
    --
    -- In addition to the above, for all vertices @u@ and @v@ of @P@
    -- (including @u = v@), if @(f(u), f(v))@ is an edge of @T@ then
    -- @(u, v)@ must be an edge of @P@. That is, @f@ maps @P@ onto the
    -- subgraph of @T@ induced by the image of @f@, and extra edges in @T@
    -- between images of vertices of @P@ are forbidden.
  | Monomorphism
    -- ^ Subgraph monomorphism (non-induced subgraph isomorphism).
    --
    -- Extra edges in @T@ between images of vertices of @P@ are allowed.
  deriving (Eq, Ord, Enum, Bounded, Show, Read)

-- | An injective mapping from the vertices of the pattern graph (keys) to
-- the vertices of the target graph (values).
type Match = IntMap Vertex

-- | Enumerate all induced subgraph isomorphisms ('Induced') or all
-- subgraph monomorphisms ('Monomorphism') from the pattern graph into the
-- target graph.
--
-- Each result is a 'Match' mapping pattern vertices to target vertices.
-- Vertex labels and edge labels must be equal for vertices and edges
-- to correspond.
--
-- The pattern graph and the target graph must be both directed or both
-- undirected; otherwise an error is raised.
match
  :: forall vl el. (HasCallStack, Hashable vl, Eq el)
  => Mode
  -> Graph vl el -- ^ pattern graph P
  -> Graph vl el -- ^ target graph T
  -> [Match]
match mode g1 g2
  | isDirected g1 /= isDirected g2 = error "ToySolver.Graph.Match.match: Different directedness between pattern and target."
  | otherwise = body 0 IntMap.empty IntMap.empty IntMap.empty
  where
    directed :: Bool
    directed = isDirected g1

    labels :: HashSet vl
    labels = HashSet.fromList $ [vertexLabel g1 u | u <- vertices g1] ++ [vertexLabel g2 u | u <- vertices g2]

    -- Classification function ψ: node label → integer class
    labelToClass :: HashMap vl Class
    labelToClass = HashMap.fromList $ zip (HashSet.toList labels) [0..]

    class1 :: UArray Vertex Class
    class1 = listArray (vertexBounds g1) [labelToClass HashMap.! vertexLabel g1 u | u <- vertices g1]

    class2 :: UArray Vertex Class
    class2 = listArray (vertexBounds g2) [labelToClass HashMap.! vertexLabel g2 u | u <- vertices g2]

    order :: [Vertex]
    order = nodeExplorationSequence g1 g2

    (levels, _parent) = preprocessGraph g1 order class1

    -- Class-wise node list of G2 (for enumeration of R2)
    classToVertices2 :: Array Class [Vertex]
    classToVertices2 = accumArray (\vs v -> v : vs) [] (0, HashSet.size labels - 1) [(class2 ! v, v) | v <- vertices g2]

    neighbors2 :: Array Vertex IntSet
    neighbors2 = listArray (vertexBounds g2) [IntSet.delete v (neighbors g2 v) | v <- vertices g2]

    body :: Int -> IntMap Vertex -> IntMap Vertex -> IntMap Int -> [Match]
    body !k !core1 !core2 !t2_cnt
      | k == numVertices g1 = return core1
      | otherwise = msum
          [ body (k + 1) (IntMap.insert u v core1) (IntMap.insert v u core2)
                 (IntMap.unionWith (+) t2_cnt (IntMap.fromSet (\_ -> 1) (neighbors2 ! v)))
          | v <- candidates, feasible v
          ]
      where
        level = levels ! k
        u = lvVertex level

        -- Algorithm 2: SelectCandidate (Enumeration of candidates v_n)
        candidates :: [Vertex]
        candidates = [v | v <- pool, v `IntMap.notMember` core2, class2 ! v == lvClass level]
          where
            pool =
              case lvParent level of
                Nothing -> classToVertices2 ! (class1 ! u)
                Just (p, isPred) ->
                  let v_tilde = core1 IntMap.! p
                   in IntMap.keys $ (if isPred then outEdges else inEdges) g2 v_tilde

        feasible :: Vertex -> Bool
        feasible v = isJust $ do
          -- Inexpensive degree filter
          guard $ lvOutdegree level <= outdegree g2 v
          guard $ lvIndegree level <= indegree g2 v

          -- F_s for non-self-loops is guaranteed by candidate selection. Check only self-loop.
          case mode of
            Induced ->
              guard $ lvSelfLoop level == IntMap.lookup v (outEdges g2 v)
            Monomorphism ->
              case lvSelfLoop level of
                Nothing -> pure ()
                Just vl -> guard $ Just vl == IntMap.lookup v (outEdges g2 v)

          -- F_c (Eq. (3)) + F_s for edge-label
          let out2 = outEdges g2 v
              in2  = inEdges g2 v
          forM_ (lvCoreOut level) $ \(w, lab) -> do
            let vw = core1 IntMap.! w
            guard $ IntMap.lookup vw out2 == Just lab
          when directed $ do
            forM_ (lvCoreIn level) $ \(w, lab) -> do
              let vw = core1 IntMap.! w
              guard $ IntMap.lookup vw in2 == Just lab

          -- Reverse direction: all handled neighbors of v are images of neighbors of u.
          -- Since we have already verified above that all images on the u side are contained in v's neighbors, a count comparison suffices.
          -- Simultaneously, we aggregate the count on the G2 side here for the lookahead rule.
          let (cntCoreOut, la1Out, la2Out) = foldl' f (0, IntMap.empty, IntMap.empty) (IntMap.keys out2)
                where
                  f (!cntCoreOut, !la1Out, !la2Out) w
                    | w == v                   = (cntCoreOut, la1Out, la2Out)
                    | w `IntMap.member` core2  = (cntCoreOut + 1, la1Out, la2Out)
                    | w `IntMap.member` t2_cnt = (cntCoreOut, IntMap.insertWith (+) (class2 ! w) 1 la1Out, la2Out)
                    | otherwise                = (cntCoreOut, la1Out, IntMap.insertWith (+) (class2 ! w) 1 la2Out)
              (cntCoreIn, la1In, la2In) = foldl' f (0, IntMap.empty, IntMap.empty) (IntMap.keys in2)
                where
                  f (!cntCoreIn, !la1In, !la2In) w
                    | w == v                   = (cntCoreIn, la1In, la2In)
                    | w `IntMap.member` core2  = (cntCoreIn + 1, la1In, la2In)
                    | w `IntMap.member` t2_cnt = (cntCoreIn, IntMap.insertWith (+) (class2 ! w) 1 la1In, la2In)
                    | otherwise                = (cntCoreIn, la1In, IntMap.insertWith (+) (class2 ! w) 1 la2In)
          when (mode == Induced) $ do
            guard $ cntCoreOut == V.length (lvCoreOut level)
            when directed $ guard $ cntCoreIn == V.length (lvCoreIn level)

          -- F_la1 (Eq. (4)(5))
          forM_ (IntMap.toList (lvLa1Out level)) $ \(c, n) -> do
            guard $ n <= IntMap.findWithDefault 0 c la1Out
          when directed $ do
            forM_ (IntMap.toList (lvLa1In level)) $ \(c, n) -> do
              guard $ n <= IntMap.findWithDefault 0 c la1In

          case mode of
            Induced -> do
              -- F_la2 (Eq. (6)(7)), class-wise
              forM_ (IntMap.toList (lvLa2Out level)) $ \(c, n) -> do
                guard $ n <= IntMap.findWithDefault 0 c la2Out
              when directed $ do
                forM_ (IntMap.toList (lvLa2In level)) $ \(c, n) -> do
                  guard $ n <= IntMap.findWithDefault 0 c la2In
            Monomorphism -> do
              let laOut   = IntMap.unionWith (+) la1Out la2Out
                  laIn    = IntMap.unionWith (+) la1In la2In
                  lvLaOut = IntMap.unionWith (+) (lvLa1Out level) (lvLa2Out level)
                  lvLaIn  = IntMap.unionWith (+) (lvLa1In level) (lvLa2In level)
              forM_ (IntMap.toList lvLaOut) $ \(c, n) -> do
                guard $ n <= IntMap.findWithDefault 0 c laOut
              when directed $ do
                forM_ (IntMap.toList lvLaIn) $ \(c, n) -> do
                  guard $ n <= IntMap.findWithDefault 0 c laIn

          pure ()
