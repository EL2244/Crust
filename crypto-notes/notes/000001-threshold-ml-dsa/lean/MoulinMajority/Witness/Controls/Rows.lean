import MoulinMajority.Proof.ResharingField
import MoulinMajority.Witness.Controls.Spec
open MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem handingF_true {G : Setup} (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) :
    handingF true t i key ρ no = resharing t i key ρ no := by
  unfold handingF resharing
  simp only [true_implies]

theorem noRows : NoRows := by
  refine ⟨fun _ t i key ρ no => handingF_true t i key ρ no, fun n r x s e hx he h => he ?_⟩
  have hs : ResharingField.fitSum n r (s + e) = ResharingField.fitSum n r s + ResharingField.fitSum n r e := (ResharingField.fitSumL n r).map_add s e
  rw [hs, ResharingField.wide_add, ← hx] at h
  exact add_eq_left.1 h.symm
end MoulinMajority.Ablation
