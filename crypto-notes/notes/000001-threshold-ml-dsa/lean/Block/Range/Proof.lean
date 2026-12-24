import Block.Range.Statement
import Common.Ladder.Main
/-! # The search and the step to the published problem at the caps -/
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Block.Range
open Common Common.Ladder
attribute [local irreducible] Ball

theorem half {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have a : Real.exp (-x) * (x + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  by_contra h
  nlinarith [mul_lt_mul_of_pos_right (not_le.1 h) (show 0 < x + 1 by linarith), mul_nonneg x0 (sub_nonneg.2 x1)]
theorem each {c} (hc : c ∈ Ball) (k : ℕ) (l : 1 ≤ k) (u : k ≤ 200) :
    (∀ a t, (Search.solver c (2 ^ (k - 1)) a t).Calls (fun _ => true) (2 ^ k)) ∧ 2 ^ k / 2 ^ 228 ≤ searching c k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Search.solves c hc (2 ^ j) (Nat.pow_le_pow_right two_pos (show j ≤ 256 by omega))
  have top : (2 : ℝ) ^ j ≤ 2 ^ 226 := pow_le_pow_right₀ (by norm_num) (by omega)
  have g := half (x := 2 ^ j / 2 ^ 226) (by positivity) ((div_le_one (by positivity)).2 top)
  rw [searching, Nat.add_sub_cancel, pow_succ', pow_succ']
  refine ⟨h.1, le_trans (le_of_eq ?_) (g.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.2))⟩
  ring
theorem search : Search := by
  refine ⟨Finset.card_pos.1 ((Nat.two_pow_pos 225).trans_le Ladder.Main.uniformBall.2.1), fun c hc => ⟨each hc, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    refine le_trans ?_ (each hc _ ?_ ?_).2 <;> norm_num
theorem mono {a b : ℕ} (h : a ≤ b) : oracleLoss a ≤ oracleLoss b := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  unfold oracleLoss; gcongr
theorem published : Published := fun n M => by
  refine ⟨by simp only [calls, hashed]; push_cast; ring, fun a b => ?_, fun a b => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · exact (mono (b := 2 ^ 128 + 2 ^ 85) (by unfold calls; omega)).trans (by norm_num [oracleLoss])
  · exact (mono (b := 2 ^ 180 + 2 ^ 85) (by unfold calls; omega)).trans (by norm_num [oracleLoss])
  · exact le_trans (by norm_num [oracleLoss]) (mono (a := 2 ^ 180) (by unfold calls; omega))
  · exact le_trans (by norm_num [oracleLoss]) (mono (a := 3534 * 2 ^ 180) (by unfold calls; omega))
  · exact le_trans (by norm_num [oracleLoss]) (mono (a := 2 ^ 192) (by unfold calls; omega))
  · exact le_trans (by norm_num [oracleLoss]) (mono (a := 2 ^ 192) (by unfold calls; omega))
end Block.Range
