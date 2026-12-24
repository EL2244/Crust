import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # The figure of the closed form -/
namespace Refine.Glaze.Play

theorem four_sum (a b c d : ℝ) : a + b + c + d = a + c + d + b := by ring
theorem factor_small {M : ℝ} (hM : M ≤ 2 ^ 64) : Real.exp (380 * M * 2 ^ 14 / 2 ^ (108.8 : ℝ)) ≤ 1.002 := by
  have top : 380 * M * 2 ^ 14 ≤ (380 * 2 ^ 64 * 2 ^ 14 : ℝ) := by linarith
  have big : (2 : ℝ) ^ 108 ≤ 2 ^ (108.8 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have : 380 * M * 2 ^ 14 / 2 ^ (108.8 : ℝ) ≤ 0.0012 := (div_le_div₀ (by positivity) top (by positivity) big).trans (by norm_num)
  exact (Real.exp_le_exp.2 this).trans ((Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le.trans (by norm_num))
theorem near_one {θ : ℝ} (e : θ = 1 - 1 / 16384) : ((2⁻¹ : ℝ) ^ 63) ^ θ ≤ 1.005 / 2 ^ 63 := by
  have l := Real.log_two_lt_d9
  have b : (0.996 : ℝ) ≤ 63 * -Real.log 2 * (1 / 16384) + 1 := by linarith
  have c : ((2⁻¹ : ℝ) ^ 63) ^ θ * Real.exp (63 * -Real.log 2 * (1 / 16384)) = 2⁻¹ ^ 63 := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.log_pow, Real.log_inv, e]
    conv_rhs => rw [← Real.exp_log (show (0 : ℝ) < 2⁻¹ ^ 63 by positivity), Real.log_pow, Real.log_inv]
    congr 1; push_cast; ring
  have y0 : 0 ≤ ((2⁻¹ : ℝ) ^ 63) ^ θ := Real.rpow_nonneg (by positivity) _
  have := (mul_le_mul_of_nonneg_left (b.trans (Real.add_one_le_exp _)) y0).trans_eq c
  clear c e
  generalize ((2⁻¹ : ℝ) ^ 63) ^ θ = y at this ⊢
  norm_num at this ⊢
  linarith
theorem step_up : (1.002 : ℝ) * 2 ^ (1.2 : ℝ) ≤ 2 ^ (1.21 : ℝ) := by
  have l := Real.log_two_gt_d9
  have b : (1.002 : ℝ) ≤ Real.log 2 * 0.01 + 1 := by linarith
  rw [show (1.21 : ℝ) = 0.01 + 1.2 by norm_num, Real.rpow_add two_pos, Real.rpow_def_of_pos two_pos 0.01]
  exact mul_le_mul_of_nonneg_right (b.trans (Real.add_one_le_exp _)) (Real.rpow_nonneg zero_le_two _)
theorem guesses_small {t : ℝ} (ht : t ≤ 2 ^ 128) : 403 * (t + 2 ^ 10) / 2 ^ 256 ≤ 0.001 / 2 ^ 63 := by
  rw [div_le_iff₀ (by positivity)]; norm_num at ht ⊢; linarith
theorem closed_figure {t M x m : ℝ} (ht : t ≤ 2 ^ 128) (hM : M ≤ 2 ^ 64) (x0 : 0 ≤ x) (m0 : 0 ≤ m) (hx : x ≤ 2⁻¹ ^ 63 + 2 ^ (1.2 : ℝ) * m) :
    403 * (t + 2 ^ 10) / 2 ^ 256 + Real.exp (380 * M * 2 ^ 14 / 2 ^ (108.8 : ℝ)) * x ^ (1 - 1 / 2 ^ 14 : ℝ) ≤
      1.01 / 2 ^ 63 + 2 ^ (1.21 : ℝ) * m ^ (1 - 1 / 16384 : ℝ) := by
  have p6 : (0.001 : ℝ) / 2 ^ 63 + 1.002 * (1.005 / 2 ^ 63) ≤ 1.01 / 2 ^ 63 := by norm_num
  have p7 : (0 : ℝ) ≤ 1.002 := by norm_num
  rw [show (1 - 1 / 2 ^ 14 : ℝ) = 1 - 1 / 16384 by norm_num]
  obtain ⟨θ, e⟩ : ∃ θ : ℝ, θ = 1 - 1 / 16384 := ⟨_, rfl⟩
  have t0 : 0 ≤ θ := by rw [e]; norm_num
  have t1 : θ ≤ 1 := by rw [e]; norm_num
  have t2 : 1.2 * θ ≤ 1.2 := mul_le_of_le_one_right (by norm_num) t1
  rw [← e]
  have split := (Real.rpow_le_rpow x0 hx t0).trans (Real.rpow_add_le_add_rpow (by positivity) (by positivity) t0 t1)
  have p2 : ((2 : ℝ) ^ (1.2 : ℝ) * m) ^ θ ≤ 2 ^ (1.2 : ℝ) * m ^ θ := by
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) m0, ← Real.rpow_mul zero_le_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two t2) (Real.rpow_nonneg m0 _)
  refine (add_le_add (guesses_small ht) (mul_le_mul (factor_small hM) (split.trans (add_le_add (near_one e) p2)) (Real.rpow_nonneg x0 _) p7)).trans ?_
  rw [mul_add, ← add_assoc, ← mul_assoc]
  exact add_le_add p6 (mul_le_mul_of_nonneg_right step_up (Real.rpow_nonneg m0 θ))
theorem open_figure {M x y : ℝ} (hM : M ≤ 2 ^ 64) (x0 : 0 ≤ x) (h : x ≤ y) :
    Real.exp (380 * M * 2 ^ 14 / 2 ^ (108.8 : ℝ)) * x ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ 1.002 * y ^ (1 - 1 / 16384 : ℝ) := by
  rw [show (1 - 1 / 2 ^ 14 : ℝ) = 1 - 1 / 16384 by norm_num]
  exact mul_le_mul (factor_small hM) (Real.rpow_le_rpow x0 h (by norm_num)) (Real.rpow_nonneg x0 _) (by norm_num)

end Refine.Glaze.Play
