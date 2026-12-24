import Pingo.Game.Inner.Base
import JointTest.Nonce.Main

/-! # Pingo: the stage that loses on a matrix that does not smooth -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function Real
open Common Common.Threshold Coin Relation
open scoped ENNReal
variable {Γ : Family} (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ)

theorem nonce_six (s : St Γ) : s.nonce 5 = s.nonce 6 := by funext pid b k j; simp [St.nonce]
theorem commit_six (s : St Γ) : s.commit key part 5 = s.commit key part 6 := by funext L pid b k j w; simp [St.commit]
theorem stage_six : stage C key part 5 = stage C key part 6 := by
  funext l x s
  cases x <;> simp only [stage, opens, proves, nonce_six, commit_six, Nat.reduceLT, if_true, if_false]
theorem runAt_six (D : Outer Γ (Bytes × Sig)) (good : Smooths key.1.2) : runAt 5 C key part D = runAt 6 C key part D := by
  have e : verdict (Γ := Γ) 5 key = verdict 6 key := by funext r; simp [verdict, good]
  simp only [runAt, hostAt, stage_six, e]

theorem matrices : Matrices := fun Γ C h deal D N g p c => by
  show winsAt 5 C h D ≤ winsAt 6 C h D + 1 / 2 ^ 219
  rw [winsAt_eq, winsAt_eq]
  refine toReal_le_add_ofReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => mean_le_one _ fun _ => runAt_le ..)) (by positivity) ?_
  refine le_trans ?_ (add_le_add le_rfl (?_ : mean (unif (Rho × Mat)) (fun a => ind ¬ Smooths a.2) ≤ _))
  · refine mean_le_add_bad _ (fun _ => mean_le_one _ fun _ => runAt_le ..) fun a _ good => ?_
    refine mean_mono _ fun d _ => le_of_eq (runAt_six C _ _ _ ?_)
    exact Classical.byContradiction good
  rw [mean_unif_prod]
  refine (mean_le _ fun _ _ => JointTest.goodMatrices).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]; simp
end Pingo.Game
