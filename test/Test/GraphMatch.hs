{-# OPTIONS_GHC -Wall #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell #-}
module Test.GraphMatch (graphMatchTestGroup) where

import Control.Monad
import Data.List (sort)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import qualified Data.Set as Set
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck
import Test.Tasty.TH
import ToySolver.Graph.Match

-- ------------------------------------------------------------------------

instance Arbitrary Mode where
  arbitrary = arbitraryBoundedEnum

type VL = Char
type EL = Int

-- | Plain description of a graph, independent of the library's representation.
data G = G
  { gDirected :: Bool
  , gLabels :: [VL]          -- ^ labels of vertices 0..n-1
  , gEdges :: Map (Int, Int) EL
  } deriving (Show)

gSize :: G -> Int
gSize = length . gLabels

toGraph :: G -> Graph VL EL
toGraph g = mk (0, gSize g - 1) (gLabels g) [(u, v, l) | ((u, v), l) <- Map.toList (gEdges g)]
  where mk = if gDirected g then digraph else graph

-- | edge label lookup (undirected edges are stored with u <= v)
edgeLabel :: G -> Int -> Int -> Maybe EL
edgeLabel g u v
  | gDirected g = Map.lookup (u, v) (gEdges g)
  | otherwise = Map.lookup (min u v, max u v) (gEdges g)

genG :: Bool -> (Int, Int) -> Gen G
genG directed (lo, hi) = do
  n <- choose (lo, hi)
  labels <- replicateM n (elements "AB")
  let ps = [(u, v) | u <- [0 .. n - 1], v <- [0 .. n - 1], directed || u <= v]
  es <- fmap concat $ forM ps $ \p -> do
    b <- frequency [(2, return True), (3, return False)]
    l <- choose (0, 1)
    return [(p, l) | b]
  return (G directed labels (Map.fromList es))

-- | Reference implementation by brute force.
bruteForce :: Mode -> G -> G -> [Match]
bruteForce mode p t = [m | m <- injections, ok m]
  where
    np = gSize p
    nt = gSize t
    injections = map (IntMap.fromList . zip [0 ..]) (go np [])
      where
        go 0 _ = [[]]
        go k used = [v : vs | v <- [0 .. nt - 1], v `notElem` used, vs <- go (k - 1) (v : used)]
    ok m = and
      [ gLabels p !! u == gLabels t !! (m IntMap.! u) | u <- [0 .. np - 1] ] &&
      and
      [ case (edgeLabel p u w, edgeLabel t (m IntMap.! u) (m IntMap.! w)) of
          (Nothing, Nothing) -> True
          (Nothing, Just _) -> mode == EdgeInduced
          (Just a, Just b) -> a == b
          (Just _, Nothing) -> False
      | u <- [0 .. np - 1], w <- [0 .. np - 1]
      ]

isDirectedWithSize :: Bool -> (Int, Int) -> (Int, Int) -> Gen (G, G)
isDirectedWithSize d sp st = (,) <$> genG d sp <*> genG d st

matchSet :: Mode -> G -> G -> Set.Set [(Int, Int)]
matchSet mode p t = Set.fromList (map IntMap.toList (match mode (toGraph p) (toGraph t)))

-- ------------------------------------------------------------------------
-- Examples

-- Graphs in Fig. 1 of the paper
case_paper_fig1 :: Assertion
case_paper_fig1 = Set.fromList (match VertexInduced g1 g2) @?= Set.singleton m
  where
    g1 = graph (1,5) "ABCBD"
               [(u,v,()) | (u,v) <- [(1,2), (1,3), (1,5), (2,3), (3,4), (3,5), (4,5)]]
    g2 = graph (1,6) "DBCBDA"
               [(u,v,()) | (u,v) <- [(1,2), (1,3), (1,6), (2,3), (3,4), (3,6), (4,5), (4,6), (5,6)]]
    m = IntMap.fromList [(1,6),(2,4),(3,3),(4,2),(5,1)]

-- Find triangles (labels A,B,C)
case_triangles :: Assertion
case_triangles = Set.fromList (match VertexInduced p t) @?= Set.fromList [m1, m2]
  where
    p = graph (0,2) "ABC" [(0,1,()), (1,2,()), (2,0,())]
    t = graph (0,5) "ABCABC"
              [(a,b,()) | (a,b) <- [(0,1), (1,2), (2,0), (2,3), (3,4), (4,5), (5,3), (0,4)]]
    m1 = IntMap.fromList [(0,0),(1,1),(2,2)]
    m2 = IntMap.fromList [(0,3),(1,4),(2,5)]

-- A path is not an induced subgraph of a triangle ...
case_path_in_triangle_induced :: Assertion
case_path_in_triangle_induced = match VertexInduced p t @?= []
  where
    p = graph (0,2) (replicate 3 ()) [(0,1,()), (1,2,())]
    t = graph (0,2) (replicate 3 ()) [(0,1,()), (1,2,()), (2,0,())]

-- ... but it is a monomorphic image of it (3! = 6 injections).
case_path_in_triangle_monomorphism :: Assertion
case_path_in_triangle_monomorphism = length (match EdgeInduced p t) @?= 6
  where
    p = graph (0,2) (replicate 3 ()) [(0,1,()), (1,2,())]
    t = graph (0,2) (replicate 3 ()) [(0,1,()), (1,2,()), (2,0,())]

case_directed_cycle :: Assertion
case_directed_cycle = do
  -- directed 3-cycle matches the 3 rotations of the target cycle only
  length (match VertexInduced p t) @?= 3
  length (match VertexInduced p (digraph (0,2) "xxx" [(0,1,()), (1,2,()), (0,2,())])) @?= 0
  where
    p = digraph (0,2) "xxx" [(0,1,()), (1,2,()), (2,0,())]
    t = digraph (0,2) "xxx" [(0,1,()), (1,2,()), (2,0,())]

case_directed_edge :: Assertion
case_directed_edge = do
  -- directed edge into a 2-vertex target having the edge reversed: one match
  match VertexInduced p t @?= [IntMap.fromList [(0,1),(1,0)]]
  where
    p = digraph (0,1) "ab" [(0,1,())]
    t = digraph (0,1) "ba" [(1,0,())]

case_edge_labels :: Assertion
case_edge_labels = do
  length (match VertexInduced (mk 'x') t) @?= 2
  length (match VertexInduced (mk 'z') t) @?= 0
  where
    mk l = graph (0,1) "AA" [(0,1,l)]
    t = graph (0,2) "AAA" [(0,1,'x'), (1,2,'y')] :: Graph Char Char

case_self_loop :: Assertion
case_self_loop = do
  -- pattern with self loop only matches vertices with self loops
  match VertexInduced p t @?= [IntMap.singleton 0 1]
  length (match VertexInduced p' t) @?= 2
  length (match EdgeInduced p' t) @?= 3
  where
    p  = graph (0,0) "A" [(0,0,())]
    p' = graph (0,0) "A" []
    t  = graph (0,2) "AAA" [(1,1,()), (0,1,())] :: Graph Char ()

case_pattern_larger_than_target :: Assertion
case_pattern_larger_than_target = do
  match VertexInduced p t @?= []
  match EdgeInduced p t @?= []
  where
    p = graph (0,2) "AAA" [] :: Graph Char ()
    t = graph (0,1) "AA" []

case_vertex_labels :: Assertion
case_vertex_labels = match VertexInduced p t @?= []
  where
    p = graph (0,0) "A" [] :: Graph Char ()
    t = graph (0,1) "BB" []

case_graph_properties :: Assertion
case_graph_properties = do
  isDirected g @?= False
  numVertices g @?= 3
  vertices g @?= [0,1,2]
  vertexBounds g @?= (0,2)
  vertexLabel g 1 @?= 'b'
  sort (edges g) @?= [(0,1,()), (1,2,())]
  IntMap.keys (outEdges g 1) @?= [0,2]
  IntMap.keys (inEdges g 1) @?= [0,2]
  degree g 1 @?= 2
  isDirected d @?= True
  sort (edges d) @?= [(0,1,()), (1,2,())]
  IntMap.keys (outEdges d 1) @?= [2]
  IntMap.keys (inEdges d 1) @?= [0]
  outdegree d 1 @?= 1
  indegree d 1 @?= 1
  degree d 1 @?= 2
  where
    g = graph (0,2) "abc" [(0,1,()), (1,2,())]
    d = digraph (0,2) "abc" [(0,1,()), (1,2,())]

case_neighbors_directed :: Assertion
case_neighbors_directed = do
  neighbors d 1 @?= IntSet.fromList [0,2]
  where
    d = digraph (0,2) "abc" [(0,1,()), (1,2,())]

-- ------------------------------------------------------------------------
-- Properties

prop_matches_bruteForce :: Bool -> Mode -> Property
prop_matches_bruteForce d mode =
  forAll (isDirectedWithSize d (1, 4) (1, 6)) $ \(p, t) ->
    let ms = map IntMap.toList (match mode (toGraph p) (toGraph t))
     in sort ms === sort (map IntMap.toList (bruteForce mode p t))

prop_no_duplicates :: Bool -> Mode -> Property
prop_no_duplicates d mode =
  forAll (isDirectedWithSize d (1, 4) (1, 6)) $ \(p, t) ->
    let ms = map IntMap.toList (match mode (toGraph p) (toGraph t))
     in length ms === Set.size (Set.fromList ms)

-- Every induced match is also a monomorphism.
prop_induced_subset_of_monomorphism :: Bool -> Property
prop_induced_subset_of_monomorphism d =
  forAll (isDirectedWithSize d (1, 4) (1, 6)) $ \(p, t) ->
    matchSet VertexInduced p t `Set.isSubsetOf` matchSet EdgeInduced p t

-- A graph always matches itself (identity), both ways.
prop_self_match :: Bool -> Mode -> Property
prop_self_match d mode =
  forAll (genG d (1, 6)) $ \g ->
    IntMap.fromList [(i, i) | i <- [0 .. gSize g - 1]]
      `elem` match mode (toGraph g) (toGraph g)

-- An induced subgraph of a graph is found in that graph.
prop_induced_subgraph_found :: Bool -> Property
prop_induced_subgraph_found d =
  forAll (genG d (1, 6)) $ \t ->
    forAll (sublistOf [0 .. gSize t - 1] `suchThat` (not . null)) $ \vs ->
      let idx = Map.fromList (zip vs [0 ..])
          p = G d [gLabels t !! v | v <- vs]
                  (Map.fromList [((idx Map.! u, idx Map.! v), l) | ((u, v), l) <- Map.toList (gEdges t), u `Map.member` idx, v `Map.member` idx])
          m = IntMap.fromList [(i, v) | (i, v) <- zip [0 ..] vs]
       in m `elem` match VertexInduced (toGraph p) (toGraph t)

-- ------------------------------------------------------------------------

graphMatchTestGroup :: TestTree
graphMatchTestGroup = $(testGroupGenerator)
