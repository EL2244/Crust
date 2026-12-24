import Aggregate.Trees.Proof.Bounds
import Aggregate.Trees.Proof.Core.Main
import Aggregate.Trees.Proof.CoreFold
import Aggregate.Trees.Proof.Descent
import Aggregate.Trees.Proof.Fidelity

/-! # Tree Moraine: the claims with no premise left on the circuits' rows -/

namespace Aggregate.Tree

theorem Proof.middleFidelity : MiddleFidelity := middle_of Core.core_rows Core.fold_rows
theorem Proof.outerFidelity : OuterFidelity := outer_of Core.core_rows Core.fold_rows
theorem Proof.enters : Enters := enters_of outerFidelity
theorem Proof.descends : Descends := descends_of middleFidelity outerFidelity
theorem Proof.whole : Whole := fun F J f b U n A hf hA Cost _ cost h lose ext grow εF εK a g hl h0 hp hg =>
  ⟨fun u => (descends F J f b hf Cost cost h lose _ ext grow εF εK a g hl h0 hp (hg u)).1,
  (headline F J f b U n A hA).trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add_right
    (descends F J f b hf Cost cost h lose _ ext grow εF εK a g hl h0 hp (hg u)).2 _) _)⟩
theorem Proof.wholeQuantum : WholeQuantum := by
  intro F J f b U W _ N i1 i2 A q d n a' e ha he hA hf M Cost _ cost h lose ext grow εF εK a g aim C Z ext' hl h0 hp hg
  exact ⟨fun u => (descends F J f b hf Cost cost h lose _ ext grow εF εK a g hl h0 hp (hg u)).1,
  (headlineQuantum F J f b U W N A q d n a' e ha he hA).trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add_right
    (descends F J f b hf Cost cost h lose _ ext grow εF εK a g hl h0 hp (hg u)).2 _) _)⟩

end Aggregate.Tree
