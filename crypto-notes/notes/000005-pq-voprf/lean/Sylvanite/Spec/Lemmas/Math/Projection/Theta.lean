import Sylvanite.Spec.Math.Projection.Defs
import Sylvanite.Spec.Lemmas.Eqns.Math.Projection.Defs
/-! # The periodised Gaussian and its Fourier series -/

namespace Sylvanite.Math.Projection
open Real Finset

theorem summable_exp_quadratic {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun j : ℤ => exp (-a * (j : ℝ) ^ 2 + b * j) := by
  have h0 : Summable fun j : ℤ => exp (-|(j : ℝ)|) := by
    apply Summable.of_nat_of_neg
    · simpa using Real.summable_exp_neg_nat
    · simpa using Real.summable_exp_neg_nat
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun j => ?_)
    (h0.mul_left (exp ((|b| + 1) ^ 2 / (4 * a))))
  rw [← exp_add]
  apply exp_le_exp.2
  have h1 : b * j ≤ |b| * |(j : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : (|b| + 1) * |(j : ℝ)| - a * |(j : ℝ)| ^ 2 ≤ (|b| + 1) ^ 2 / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|b| + 1 - 2 * a * |(j : ℝ)|)]
  rw [sq_abs] at h2
  linarith

theorem coef_pos {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (m : ℤ) : 0 < coef t c m := by
  unfold coef
  have := pi_pos
  positivity

theorem summable_coef {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : Summable (coef t c) := by
  have := pi_pos
  have h := (summable_exp_quadratic (a := π ^ 2 / (t * c ^ 2)) (by positivity) 0).mul_left
    (√(π / t) / c)
  refine h.congr fun m => ?_
  unfold coef
  congr 2
  ring

theorem summable_theta {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (v : ℝ) :
    Summable fun j : ℤ => exp (-t * (v + j * c) ^ 2) := by
  have h := (summable_exp_quadratic (a := t * c ^ 2) (by positivity) (-2 * t * v * c)).mul_left
    (exp (-t * v ^ 2))
  refine h.congr fun m => ?_
  rw [← exp_add]
  congr 1
  ring

theorem summable_coef_mul {t c : ℝ} (ht : 0 < t) (hc : 0 < c) {g : ℤ → ℝ}
    (hg : ∀ m, |g m| ≤ 1) : Summable fun m => coef t c m * g m := by
  refine Summable.of_norm_bounded (summable_coef ht hc) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coef_pos ht hc m)]
  exact mul_le_of_le_one_right (coef_pos ht hc m).le (hg m)

/-- Poisson summation. -/
theorem hasSum_theta {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (v : ℝ) :
    HasSum (fun m : ℤ => coef t c m * cos (2 * π * m * v / c)) (theta t c v) := by
  have hπ := pi_pos
  set a : ℝ := π / (t * c ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have hsq : √(π / t) / c = √a := by
    have : a = π / t / c ^ 2 := by rw [ha]; field_simp
    rw [this, Real.sqrt_div' (π / t) (by positivity : 0 ≤ c ^ 2), Real.sqrt_sq hc.le]
  have P := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha0)
    (-Complex.I * (v / c : ℝ))
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hR : ∀ n : ℤ, Complex.exp (-π / (a : ℂ) * (n + Complex.I * (-Complex.I * (v / c : ℝ))) ^ 2)
      = ((exp (-t * (v + n * c) ^ 2) : ℝ) : ℂ) := by
    intro n
    have : Complex.I * (-Complex.I * ((v / c : ℝ) : ℂ)) = ((v / c : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]; simp
    rw [this, ha]
    push_cast
    congr 1
    field_simp
    ring
  have hL : ∀ n : ℤ, Complex.exp (-π * (a : ℂ) * n ^ 2 + 2 * π * (-Complex.I * (v / c : ℝ)) * n)
      = ((exp (-(π * n) ^ 2 / (t * c ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((-(2 * π * n * v / c) : ℝ) : ℂ) * Complex.I) := by
    intro n
    rw [ha]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    field_simp
  simp_rw [hR, hL] at P
  rw [← Complex.ofReal_tsum] at P
  have hpow : (a : ℂ) ^ (1 / 2 : ℂ) = ((√a : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha0.le]; norm_num
  rw [hpow] at P
  have hsa : 0 < √a := Real.sqrt_pos.2 ha0
  have hS : Summable fun n : ℤ => ((exp (-(π * n) ^ 2 / (t * c ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((-(2 * π * n * v / c) : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm_bounded
      (summable_exp_quadratic (a := π ^ 2 / (t * c ^ 2)) (by positivity) 0) fun n => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), mul_one]
    apply le_of_eq
    congr 1
    ring
  have hre := Complex.hasSum_re hS.hasSum
  rw [P] at hre
  have h2 := hre.mul_left (√a)
  have e1 : theta t c v =
      √a * (1 / ((√a : ℝ) : ℂ) * ((∑' n : ℤ, exp (-t * (v + n * c) ^ 2) : ℝ) : ℂ)).re := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, theta,
      ← mul_assoc, mul_one_div_cancel hsa.ne', one_mul]
  rw [e1]
  refine (funext fun m => ?_ : _ = fun m : ℤ => coef t c m * cos (2 * π * m * v / c)) ▸ h2
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_neg, coef, hsq]
  ring

theorem exp_le_theta {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (v : ℝ) (j : ℤ) :
    exp (-t * (v + j * c) ^ 2) ≤ theta t c v :=
  (summable_theta ht hc v).le_tsum j fun _ _ => (exp_pos _).le

theorem hasSum_coef {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : HasSum (coef t c) (theta t c 0) := by
  simpa using hasSum_theta ht hc 0

theorem theta_le_theta_zero {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (v : ℝ) :
    theta t c v ≤ theta t c 0 :=
  hasSum_le (fun m => mul_le_of_le_one_right (coef_pos ht hc m).le (cos_le_one _))
    (hasSum_theta ht hc v) (hasSum_coef ht hc)

theorem theta_neg {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (v : ℝ) : theta t c (-v) = theta t c v := by
  refine (hasSum_theta ht hc (-v)).unique ?_
  have : ∀ m : ℤ, cos (2 * π * m * -v / c) = cos (2 * π * m * v / c) := fun m => by
    rw [← cos_neg]; congr 1; ring
  simpa only [this] using hasSum_theta ht hc v

end Sylvanite.Math.Projection
