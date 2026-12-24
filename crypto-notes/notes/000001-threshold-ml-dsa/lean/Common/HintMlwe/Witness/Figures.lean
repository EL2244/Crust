import Common.HintMlwe.Statement
/-! # The premises and the tail at one realistic size -/
namespace Common.HintMlwe
set_option exponentiation.threshold 1100

theorem figures_hold : HintFigures := by
  have hw : width 20 2048 80000 ^ 2 = (1 / 20 ^ 2 + 80000 / (2048 ^ 2 - 4))⁻¹ := Real.sq_sqrt (by norm_num)
  refine ⟨by rw [hw]; norm_num, Real.le_sqrt_of_sq_le (by norm_num), ?_⟩
  have e : Real.exp (-(1 / 128) * 80000) = (Real.exp 1 ^ 625)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have h1 : (2 : ℝ) ^ 900 ≤ Real.exp 1 ^ 625 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9]) 625)
  have h2 : ((Real.exp 1 ^ 625)⁻¹ : ℝ) ≤ (2 ^ 900)⁻¹ := inv_anti₀ (by positivity) h1
  rw [e]
  calc _ ≤ (128 : ℝ) * (2 ^ 900)⁻¹ / (1 - 49 * (1 / 128)) ^ 1024 + (1024 : ℕ) / 2 ^ 256 := by gcongr
    _ ≤ (1 / 2 ^ 170 : ℝ) := by norm_num

end Common.HintMlwe
