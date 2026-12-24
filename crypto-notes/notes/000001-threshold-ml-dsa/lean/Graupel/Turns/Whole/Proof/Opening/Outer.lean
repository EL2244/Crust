import Graupel.Turns.Whole.Proof.Opening.Plan
import Graupel.Turns.Whole.Proof.OutCoins
import Graupel.Turns.Whole.Proof.OutMu
import Graupel.Turns.Whole.Proof.Through
/-! # Graupel with tokens, the count at the opening: the outer hops and the adversary's limits -/
noncomputable section
namespace Graupel.Turns.Whole.Opening
open Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

theorem ideal_for (strict : Bool) : ideal F Z C strict = idealFor F Z C (goal F Z) strict := by
  unfold ideal idealFor listed verdict cell
  rfl
theorem outer_holds : Outer := fun _ F Z C A _ _ => by
  beta_reduce
  rw [ideal_for]
  exact outer_for F Z C _ (fun a g g' e => by simp only [goal, Model.forged, e]) A
theorem mus : Mus := fun _ F Z C A _ _ v M gains sends => by
  rw [ideal_for, ideal_for]
  exact mus_for F Z C _ (Mu.brief_forged F Z _ _) A v M gains sends
theorem through : Through := fun _ _ _ _ A _ _ => through_wide A
end Graupel.Turns.Whole.Opening
