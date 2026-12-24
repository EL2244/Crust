import Common.Tools.Mean
open Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async.Count
open Function
open scoped ENNReal Classical

theorem mean_ind_mem {α : Type} (p : PMF α) (S : Set α) : mean p (fun a => ind (a ∈ S)) = p.toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply]
  unfold mean ind
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ S <;> simp [h]

end Gyre.Async.Count
