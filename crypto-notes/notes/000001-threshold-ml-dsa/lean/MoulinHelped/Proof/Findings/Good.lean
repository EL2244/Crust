import Moulin.Proof.Signer.Whole.Gadget
import MoulinHelped.Proof.Findings.GoodCoins
open Moulin.Proof
noncomputable section
namespace MoulinHelped.Find
open Classical
open Moulin (Fp)

theorem bit_sign {v : Dealt} {y : MoulinMajority.Vals} {n : ℕ} (h : (y n).1 = v false n ^ 2 ∧ v false n ≠ 0) :
    read v (bit (signsOf y n)) = 0 ∨ read v (bit (signsOf y n)) = 1 := by
  have hr := (Up.root_spec (v false n)).2
  have hr' : sqrtLow (y n).1 * sqrtLow (y n).1 = v false n * v false n := by rw [h.1, sq]; exact hr
  have hs : read v (signsOf y n) = (sqrtLow (y n).1)⁻¹ * v false n := rfl
  have hb : read v (bit (signsOf y n)) = (2 : Fp)⁻¹ * (1 + read v (signsOf y n)) := rfl
  rw [hb, hs]
  rcases mul_self_eq_mul_self_iff.1 hr' with e | e
  · right; rw [e, inv_mul_cancel₀ h.2, one_add_one_eq_two]; exact inv_mul_cancel₀ (by decide)
  · left; rw [e, inv_neg, neg_mul, inv_mul_cancel₀ h.2]; norm_num

theorem block_sure {v : Dealt} (e cx : ℕ → Affine) : SureW v (fun _ => True) (nonceBlock e cx) := by
  unfold nonceBlock
  exact SureW.bind (fun _ _ => SureW.mono (fun _ _ => trivial) sureW_tell) (SureW.mono (fun _ _ => trivial) sureW_times)

theorem good : Good := by
  intro G t ht hK v y r hy
  obtain ⟨S, key, K, rfl⟩ : ∃ S key K, t = .batch S key K := by
    cases t with
    | batch S key K => exact ⟨S, key, K, rfl⟩
    | keygen => simp [Task.attempts] at hK
    | reshare => simp [Task.attempts] at hK
  refine sure_of_sureW (Q := fun _ => True) ?_
  have e : (Task.batch S key K).plan.program (signsOf y) (candidateOf (Task.batch S key K) r) =
      batchProgram (Task.batch S key K).row (cell true) (signsOf y) K.attempts (candidateOf (Task.batch S key K) r) := by
    obtain ⟨K, k, w⟩ := K
    simp only [Task.plan]
  rw [e]
  unfold batchProgram
  refine SureW.bind (fun _ _ => SureW.pure' trivial) (SureW.par (Q := fun _ => True) ?_ (coins_sure ?_))
  · exact SureW.bind (fun _ _ => SureW.bind (fun _ _ => SureW.pure' trivial)
      (SureW.all fun _ _ => SureW.mono (fun _ _ => trivial) sureW_masked)) (SureW.all fun _ _ => block_sure _ _)
  · intro i hi j hj
    have hn : 61952 * K.attempts + 764 * i + j < (Task.batch S key K).plan.signs := by
      show _ < 62716 * K.attempts
      nlinarith
    exact bit_sign (hy _ hn)

end MoulinHelped.Find
