import MoulinHelped.Adaptive.OnBytes.Quantum.Statement
/-! # The factor of the walk at depth 2^32 -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open _root_.Adaptive.Tables (Box)

theorem figure_holds : Figure := by
  intro B W W0
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log (2 ^ 32) / 14 := ⟨_, rfl⟩
  rw [← hs]
  have eJ : Real.exp ((7 : ℕ) * s) = 2 ^ 16 := by
    have : ((7 : ℕ) : ℝ) * s = Real.log (2 ^ 16) := by rw [hs, Real.log_pow, Real.log_pow]; push_cast; ring
    rw [this, Real.exp_log (by positivity)]
  have t0 := Real.exp_pos s
  have t7 : Real.exp s ^ 7 = 2 ^ 16 := by rw [← Real.exp_nat_mul, eJ]
  have lo : (4.876 : ℝ) ≤ Real.exp s := by
    refine le_of_not_gt fun h => ?_
    have := pow_lt_pow_left₀ h t0.le (n := 7) (by norm_num)
    rw [t7] at this; norm_num at this
  have hi : Real.exp s ≤ 4.8761 := by
    refine le_of_not_gt fun h => ?_
    have := pow_lt_pow_left₀ h (by norm_num) (n := 7) (by norm_num)
    rw [t7] at this; norm_num at this
  have iv : (0.20508 : ℝ) ≤ (Real.exp s)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) t0]; exact hi.trans (by norm_num)
  have sg : Quantum.Weak.sigma s ≤ 1.4657 := by
    have c : (1.5939 : ℝ) ≤ √((Real.exp s + (Real.exp s)⁻¹) / 2) := Real.le_sqrt_of_sq_le (by norm_num at lo iv ⊢; linarith)
    rw [Quantum.Weak.sigma, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, div_le_iff₀ (lt_of_lt_of_le (by norm_num) c)]
    norm_num at c hi iv ⊢; linarith
  have sd : √((2 ^ 32 : ℕ) : ℝ) = 2 ^ 16 := by
    rw [show ((2 ^ 32 : ℕ) : ℝ) = (2 ^ 16) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
  have sw : √(2 ^ 32 * W) = 2 ^ 16 * √W := by
    rw [Real.sqrt_mul (by positivity), show (2 ^ 32 : ℝ) = (2 ^ 16) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [Box.reach, Real.exp_neg, eJ, sd, sw]
  have := mul_le_mul_of_nonneg_right sg (Real.sqrt_nonneg B)
  have b0 := Real.sqrt_nonneg B
  have w0 := Real.sqrt_nonneg W
  norm_num at this ⊢
  nlinarith
end MoulinHelped.Adaptive.OnBytes.Superposed
