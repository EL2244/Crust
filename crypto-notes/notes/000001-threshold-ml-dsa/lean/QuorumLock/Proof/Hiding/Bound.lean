import QuorumLock.Proof.Hiding.SpanEvent
import QuorumLock.Proof.Hiding.Hits
import QuorumLock.Proof.Span.Sum
/-! # The bound for deterministic adversaries -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

theorem tree_hiding : TreeHiding := treeHiding_of bound_hit bound_span
theorem tree_hiding_one_count : TreeHidingOneCount := treeHidingOneCount_of tree_hiding

end QuorumLock
