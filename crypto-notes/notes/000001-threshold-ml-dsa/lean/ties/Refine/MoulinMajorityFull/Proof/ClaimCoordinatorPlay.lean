import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorSpec
import Refine.MoulinMajorityFull.Proof.ClaimFedComp
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {γ δ : Type}

theorem tabAns_eq {Z : Type} {V : Z → Type} (t : (z : Z) → V z) : tabAns t = ans1 t := by
  funext z; rcases z with e | z
  · exact e.elim
  · rfl
theorem distOn_eq_distWith {Q σ : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R γ) (s : σ) :
    distOn ans p s = lawWith ans p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [distOn, lawWith, ih]
  | ask x k ih => simp only [distOn, lawWith, ih]

end Refine.MoulinMajorityFull.Coordinator
