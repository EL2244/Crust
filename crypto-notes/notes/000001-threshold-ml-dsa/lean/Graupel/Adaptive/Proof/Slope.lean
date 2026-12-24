import Graupel.Adaptive.Statement
import Common.Tools.GaussShift
noncomputable section
namespace Graupel.Adaptive
open Real Common Common.Gauss
open scoped ENNReal

theorem summable_slope {s : ℝ} (hs : 1 ≤ s) : Summable fun n : ℤ => |(n : ℝ)| * exp (-2 * π ^ 2 * s ^ 2 * n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (summable_rho (s := 1) one_pos 0)
  have h1 : |(n : ℝ)| ≤ exp ((n : ℝ) ^ 2) := by
    have := add_one_le_exp ((n : ℝ) ^ 2)
    have h2 := sq_abs (n : ℝ)
    nlinarith [sq_nonneg (|(n : ℝ)| - 1), abs_nonneg (n : ℝ)]
  have h3 : 1 ≤ s ^ 2 := by nlinarith
  have h4 : 9 ≤ π ^ 2 * s ^ 2 := by nlinarith [pi_sq_gt]
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
  rw [← exp_add, rho]
  refine exp_le_exp.2 ?_
  have := sq_nonneg (n : ℝ)
  simp only [sub_zero, one_pow, mul_one]
  nlinarith

theorem theta_sub_le {α s : ℝ} (hα : 1 ≤ α) (hs : α ≤ s) (u v : ℝ) :
    |theta s u - theta s v| ≤ s * √(2 * π) * (2 * π * ∑' n : ℤ, |(n : ℝ)| * exp (-2 * π ^ 2 * α ^ 2 * n ^ 2)) * |u - v| := by
  have hs0 : 0 < s := by linarith
  let F (x : ℝ) (n : ℤ) : ℂ :=
    Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * x) * n)
  have hF (x : ℝ) (n : ℤ) : F x n = (exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) *
      Complex.exp (Complex.I * ((2 * π * x * n : ℝ) : ℂ)) := by
    simp only [F]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hd (n : ℤ) : ‖F u n - F v n‖ ≤ 2 * π * |u - v| * (|(n : ℝ)| * exp (-2 * π ^ 2 * α ^ 2 * n ^ 2)) := by
    have e : F u n - F v n = (exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) * (Complex.exp (Complex.I * ((2 * π * v * n : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * π * (u - v) * n : ℝ) : ℂ)) - 1)) := by
      rw [hF, hF, mul_sub (Complex.exp _), ← Complex.exp_add, mul_one, ← mul_sub]; congr 3; push_cast; ring
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have b := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * (u - v) * n)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at b
    have c : exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) ≤ exp (-2 * π ^ 2 * α ^ 2 * n ^ 2) := by
      refine exp_le_exp.2 ?_
      have : α ^ 2 ≤ s ^ 2 := by nlinarith
      have : π ^ 2 * α ^ 2 * n ^ 2 ≤ π ^ 2 * s ^ 2 * n ^ 2 := by gcongr
      linarith
    calc _ ≤ exp (-2 * π ^ 2 * α ^ 2 * n ^ 2) * (2 * π * |u - v| * |(n : ℝ)|) := by gcongr
      _ = _ := by ring
  have sF (x : ℝ) : Summable (F x) := by
    refine Summable.of_norm_bounded (summable_rho (s := 1) one_pos 0) fun n => ?_
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, rho]
    refine exp_le_exp.2 ?_
    have h3 : 1 ≤ s ^ 2 := by nlinarith
    have h4 : 9 ≤ π ^ 2 * s ^ 2 := by nlinarith [pi_sq_gt]
    have := sq_nonneg (n : ℝ)
    simp only [sub_zero, one_pow, mul_one]
    nlinarith
  have hb := tsum_of_norm_bounded ((summable_slope hα).mul_left (2 * π * |u - v|)).hasSum hd
  rw [tsum_mul_left, (sF u).tsum_sub (sF v)] at hb
  have hc : 0 < s * √(2 * π) := by positivity
  have e : ((theta s u - theta s v : ℝ) : ℂ) = ((s * √(2 * π) : ℝ) : ℂ) * (∑' n, F u n - ∑' n, F v n) := by
    rw [Complex.ofReal_sub, theta_poisson hs0, theta_poisson hs0]; ring
  calc |theta s u - theta s v| = ‖((theta s u - theta s v : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = s * √(2 * π) * ‖∑' n, F u n - ∑' n, F v n‖ := by
        rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    _ ≤ s * √(2 * π) * (2 * π * |u - v| * ∑' n : ℤ, |(n : ℝ)| * exp (-2 * π ^ 2 * α ^ 2 * n ^ 2)) := by gcongr
    _ = _ := by ring

theorem slope_nonneg {α : ℝ} (hα : 1 ≤ α) : 0 ≤ slope α :=
  div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity)) (by linarith [delta_lt_one hα])

theorem theta_div_exp {α s : ℝ} (hα : 1 ≤ α) (hs : α ≤ s) (u v : ℝ) : theta s u / theta s v ≤ exp (slope α * |u - v|) := by
  have hs0 : 0 < s := by linarith
  have tv := theta_pos hs0 v
  have hq : 0 < 1 - delta α := by linarith [delta_lt_one hα]
  have h1 := (abs_le.1 (theta_sub_le hα hs u v)).2
  have h2 := (theta_mem (by linarith) hs v).1
  have h3 := add_one_le_exp (slope α * |u - v|)
  have h4 := mul_nonneg (slope_nonneg hα) (abs_nonneg (u - v))
  have e : s * √(2 * π) * (2 * π * ∑' n : ℤ, |(n : ℝ)| * exp (-2 * π ^ 2 * α ^ 2 * n ^ 2)) * |u - v| =
      s * √(2 * π) * (1 - delta α) * (slope α * |u - v|) := by unfold slope; field_simp
  rw [e] at h1
  rw [div_le_iff₀ tv]
  nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_right h3 tv.le]

/-- One shifted draw. -/
theorem renyi_gauss_slope {α s a : ℝ} (hα : 1 ≤ α) (hs : α ≤ s) (ha : 1 < a) (u v : ℝ) :
    renyi a (gauss s u) (gauss s v) ≤
      .ofReal (exp (a * (a - 1) * (u - v) ^ 2 / (2 * s ^ 2) + 2 * a * |u - v| * slope α)) := by
  have hs0 : 0 < s := by linarith
  have tu := theta_pos hs0 u
  have tv := theta_pos hs0 v
  rw [renyi_gauss_eq hs0.ne', exp_add]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  set w := a * u + (1 - a) * v
  have e : theta s w / (theta s u ^ a * theta s v ^ (1 - a)) = theta s w / theta s v * (theta s v / theta s u) ^ a := by
    rw [div_rpow tv.le tu.le, rpow_sub tv, rpow_one]
    have := (rpow_pos_of_pos tu a).ne'
    have := (rpow_pos_of_pos tv a).ne'
    field_simp
  have h1 := theta_div_exp hα hs w v
  have h2 := rpow_le_rpow (div_pos tv tu).le (theta_div_exp hα hs v u) (by linarith : 0 ≤ a)
  rw [← exp_mul, abs_sub_comm] at h2
  rw [show w - v = a * (u - v) by simp only [w]; ring, abs_mul, abs_of_pos (by linarith : 0 < a)] at h1
  rw [e, show 2 * a * |u - v| * slope α = slope α * (a * |u - v|) + slope α * |u - v| * a by ring, exp_add]
  exact mul_le_mul h1 h2 (by positivity) (exp_pos _).le

end Graupel.Adaptive
