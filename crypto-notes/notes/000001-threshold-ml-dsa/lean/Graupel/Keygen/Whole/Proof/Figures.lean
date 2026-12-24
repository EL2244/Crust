import Graupel.Keygen.Whole.Statement.Claim
/-! # Key generation: the figures of the bound -/
noncomputable section
namespace Graupel.Keygen.Whole
open Real

theorem Figure.up (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (2 : ℝ) ^ (x - n) ≤ (1 + x) / 2 ^ n := by
  rw [rpow_sub two_pos, rpow_natCast]; gcongr
  simpa [one_add_one_eq_two] using rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
theorem Figure.low (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) : (1 + 0.693 * x + (0.693 * x) ^ 2 / 2) / 2 ^ n ≤ (2 : ℝ) ^ (x - n) := by
  rw [rpow_sub two_pos, rpow_natCast, rpow_def_of_pos two_pos]; gcongr
  refine (quadratic_le_exp_of_nonneg (by positivity)).trans (exp_le_exp.2 ?_)
  gcongr; linarith [log_two_gt_d9]
theorem figures : Figures := by
  refine ⟨fun n h => ?_, ?_⟩
  · have a := Figure.up 137 (x := 0.74) (by norm_num) (by norm_num)
    have b := Figure.up 134 (x := 0.12) (by norm_num) (by norm_num)
    have c := Figure.up 139 (x := 0.1) (by norm_num) (by norm_num)
    have d := Figure.low 131 (x := 0.5) (by norm_num)
    have e : 3 * n / (Checks.P' : ℝ) ^ 12 ≤ 3 * 2 ^ 256 / Checks.P' ^ 12 := by gcongr
    unfold checks
    norm_num [Checks.P'] at a b c d e ⊢
    linarith
  · have a := Figure.up 12 (x := 0.13) (by norm_num) (by norm_num)
    have b := Figure.up 134 (x := 0.7) (by norm_num) (by norm_num)
    have c := Figure.low 128 (x := 0.3) (by norm_num)
    have d := Figure.up 14 (x := 0.6) (by norm_num) (by norm_num)
    have e : (2 : ℝ) ^ (-128 : ℝ) = 1 / 2 ^ 128 := by rw [rpow_neg two_pos.le, one_div]; norm_cast
    have f : exp (640 * 2 ^ (-11.87 : ℝ)) ≤ 1.194 := by
      refine (exp_le_exp.2 (show _ ≤ (0.1766 : ℝ) by norm_num at a ⊢; linarith)).trans ?_
      have := exp_bound' (x := 0.1766) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    have g : exp (640 * 2 ^ (-11.87 : ℝ)) * (2 ^ (-128 : ℝ) + 2 ^ (-133.3 : ℝ)) ≤ 2 ^ (-127.7 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right f (by positivity)).trans ?_
      rw [e]; norm_num at b c ⊢; linarith
    have k : exp (2 ^ (-13.4 : ℝ)) ≤ 2 ^ (0.01 : ℝ) := by
      rw [rpow_def_of_pos two_pos 0.01]; refine exp_le_exp.2 ?_
      norm_num at d ⊢; linarith [log_two_gt_d9]
    refine (mul_le_mul k (rpow_le_rpow (by positivity) g (by norm_num)) (by positivity) (by positivity)).trans ?_
    rw [← rpow_mul two_pos.le, ← rpow_add two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
end Graupel.Keygen.Whole
