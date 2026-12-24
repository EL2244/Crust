import MoulinMajority.Proof.AlgVals
import MoulinHelped.Witness.Controls.Spec
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem cut_sub'' (m : ℕ × ℕ) (x y : Vals) : cut m (x - y) = cut m x - cut m y := (cutL m).map_sub x y

theorem shareF_move {G : Setup} (P : Plan) (t : Task G) (i : Party G) (o o' : PartyState G) (e : ℕ → Fq) (hk0 : t.slots = 0)
    (h : P.points t i o' true = P.points t i o true + ofQ e) : shareF false P t i o' = shareF false P t i o := by
  funext n
  simp only [shareF, Plan.weightedMask, Plan.nonceMask, if_pos hk0, h, Bool.false_eq_true, if_false, Pi.add_apply, Pi.zero_apply, add_zero,
    Prod.fst_add, Pi.smul_apply, ofQ, smul_eq_mul, Prod.fst_mul]

theorem noPads : NoPads := by
  refine ⟨fun _ P t i o => rfl, fun G P t i o o' e k hi hk0 hw hk he hd hp h => ?_⟩
  have hy : ∀ c, yF false P t i o' c = yF false P t i o c := fun c => by
    simp only [yF, shareF_move P t i o o' e hk0 hp, hd]
  have hr : P.weightedMask t i o' = P.weightedMask t i o + weightIn t.rounders i • ofQ e := by
    simp only [Plan.weightedMask, Plan.nonceMask, if_pos hk0, hp, smul_add]
  have key : fieldF false P t i o' = fieldF false P t i o - cut (0, 2816 * t.candidates) (weightIn t.rounders i • ofQ e) := by
    simp only [fieldF, if_pos hi, hy, hr, Bool.false_eq_true, if_false, add_zero]
    rw [← cut_sub'']
    congr 1
    abel
  rw [key, sub_eq_self] at h
  have h2 := congrArg (fun v : Vals => (v k).2) h
  simp only [cut, if_pos hk, Pi.smul_apply, ofQ, smul_eq_mul, Prod.snd_mul, Pi.zero_apply, Prod.snd_zero] at h2
  exact (mul_ne_zero hw he) h2
end MoulinHelped.Ablation
