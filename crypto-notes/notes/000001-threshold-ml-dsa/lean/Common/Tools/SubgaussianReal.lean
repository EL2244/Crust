import Mathlib
/-! # Facts on reals for subgaussian bounds -/
noncomputable section
namespace Common.Subgaussian
open Real MeasureTheory
open scoped ENNReal Nat

/-- The density of the standard normal distribution. -/
def w (g : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-g ^ 2 / 2)
theorem w_pos (g : ℝ) : 0 < w g := by unfold w; positivity

theorem w_sq_eq (b g : ℝ) : w g * exp (b * g ^ 2 / 2) = (√(2 * π))⁻¹ * exp (-((1 - b) / 2) * g ^ 2) := by
  unfold w; rw [mul_assoc, ← exp_add]; congr 2; ring
theorem w_lin_eq (c g : ℝ) :
    w g * exp (c * g) = exp (c ^ 2 / 2) * ((√(2 * π))⁻¹ * exp (-(1 / 2) * (g - c) ^ 2)) := by
  unfold w; rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
theorem integrable_w_sq {b : ℝ} (hb : b < 1) : Integrable fun g => w g * exp (b * g ^ 2 / 2) := by
  simp_rw [w_sq_eq]; exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _
theorem integrable_w_lin (c : ℝ) : Integrable fun g => w g * exp (c * g) := by
  simp_rw [w_lin_eq]
  exact (((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_sub_right c).const_mul _).const_mul _
theorem integral_w_sq {b : ℝ} (hb : b < 1) : ∫ g, w g * exp (b * g ^ 2 / 2) = (√(1 - b))⁻¹ := by
  simp_rw [w_sq_eq]
  rw [integral_const_mul, integral_gaussian]
  have h1 : 0 < 1 - b := by linarith
  have h2 : π / ((1 - b) / 2) = (2 * π) / (1 - b) := by field_simp
  rw [h2, Real.sqrt_div' _ h1.le]
  have h3 : 0 < √(2 * π) := by positivity
  have h4 : 0 < √(1 - b) := Real.sqrt_pos.2 h1
  field_simp
theorem integral_w_lin (c : ℝ) : ∫ g, w g * exp (c * g) = exp (c ^ 2 / 2) := by
  simp_rw [w_lin_eq]
  rw [integral_const_mul, integral_const_mul, integral_sub_right_eq_self (fun g => exp (-(1 / 2) * g ^ 2)) c,
    integral_gaussian]
  have h2 : π / (1 / 2) = 2 * π := by ring
  rw [h2]
  have h3 : 0 < √(2 * π) := by positivity
  field_simp
theorem lintegral_w_sq {b : ℝ} (hb : b < 1) : ∫⁻ g, .ofReal (w g * exp (b * g ^ 2 / 2)) = .ofReal (√(1 - b))⁻¹ := by
  rw [← integral_w_sq hb, ofReal_integral_eq_lintegral_ofReal (integrable_w_sq hb)
    (ae_of_all _ fun g => (mul_pos (w_pos g) (exp_pos _)).le)]
theorem lintegral_w_lin (c : ℝ) : ∫⁻ g, .ofReal (w g * exp (c * g)) = .ofReal (exp (c ^ 2 / 2)) := by
  rw [← integral_w_lin c, ofReal_integral_eq_lintegral_ofReal (integrable_w_lin c)
    (ae_of_all _ fun g => (mul_pos (w_pos g) (exp_pos _)).le)]

/-- `-log (1 - u) ≤ u + u²/(2 (1 - U))` for `|u| ≤ U < 1`. -/
theorem neg_log_le {u U : ℝ} (hu : |u| ≤ U) (hU : U < 1) : -log (1 - u) ≤ u + u ^ 2 / (2 * (1 - U)) := by
  have h1 : 0 < 1 - u := by linarith [le_abs_self u]
  have hz : ‖(-u : ℂ)‖ < 1 := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; linarith
  have h := Complex.norm_log_one_add_sub_self_le hz
  have e : Complex.log (1 + -(u : ℂ)) - -(u : ℂ) = ((log (1 - u) + u : ℝ) : ℂ) := by
    rw [← sub_eq_add_neg, show (1 : ℂ) - u = ((1 - u : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h1.le]
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have h2 : 0 < 1 - |u| := by linarith
  have h4 : (1 - |u|)⁻¹ ≤ (1 - U)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h3 : u ^ 2 * (1 - |u|)⁻¹ / 2 ≤ u ^ 2 / (2 * (1 - U)) :=
    calc u ^ 2 * (1 - |u|)⁻¹ / 2 ≤ u ^ 2 * (1 - U)⁻¹ / 2 := by gcongr
      _ = u ^ 2 / (2 * (1 - U)) := by
        rw [← div_eq_mul_inv, div_div, mul_comm (1 - U)]
  linarith [neg_le_abs (log (1 - u) + u)]
theorem inv_sqrt_le {u U : ℝ} (hu : |u| ≤ U) (hU : U < 1) : (√(1 - u))⁻¹ ≤ exp (u / 2 + u ^ 2 / (4 * (1 - U))) := by
  have h1 : 0 < 1 - u := by linarith [le_abs_self u]
  have hl := neg_log_le hu hU
  set X := u / 2 + u ^ 2 / (4 * (1 - U))
  have hX : -(2 * X) ≤ log (1 - u) := by
    have : 2 * X = u + u ^ 2 / (2 * (1 - U)) := by
      simp only [X]; have : (1 - U) ≠ 0 := by linarith
      field_simp; ring
    linarith
  have h2 : exp (-X) ≤ √(1 - u) := by
    have e : √(exp (-(2 * X))) = exp (-X) := by
      rw [show -(2 * X) = -X + -X by ring, exp_add, Real.sqrt_mul_self (exp_pos _).le]
    rw [← e]
    exact Real.sqrt_le_sqrt ((exp_le_exp.2 hX).trans_eq (exp_log h1))
  calc (√(1 - u))⁻¹ ≤ (exp (-X))⁻¹ := inv_anti₀ (exp_pos _) h2
    _ = exp X := by rw [exp_neg, inv_inv]

theorem six_pow_mul_factorial_le (n : ℕ) : 6 ^ n * n ! ≤ (2 * n + 1)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : (2 * (n + 1) + 1)! = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1)!) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ]
    rw [e1, pow_succ, Nat.factorial_succ n]
    have : 6 * (n + 1) ≤ (2 * n + 3) * (2 * n + 2) := by nlinarith
    calc 6 ^ n * 6 * ((n + 1) * n !) = (6 * (n + 1)) * (6 ^ n * n !) := by ring
      _ ≤ ((2 * n + 3) * (2 * n + 2)) * (2 * n + 1)! := Nat.mul_le_mul this ih
      _ = _ := by ring
theorem sinh_le_mul_exp {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * exp (x ^ 2 / 6) := by
  rw [sinh_eq_tsum, exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
  refine x.hasSum_sinh.summable.tsum_le_tsum (fun n => ?_)
    ((NormedSpace.expSeries_summable' (𝕂 := ℝ) (x ^ 2 / 6)).mul_left x)
  simp only [smul_eq_mul, div_pow, ← pow_mul]
  have hf : (0 : ℝ) < (2 * n + 1)! := by exact_mod_cast Nat.factorial_pos _
  have hf' : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos _
  have hle : (6 : ℝ) ^ n * n ! ≤ (2 * n + 1)! := by exact_mod_cast six_pow_mul_factorial_le n
  rw [show x * ((n ! : ℝ)⁻¹ * (x ^ (2 * n) / 6 ^ n)) = x ^ (2 * n + 1) / (6 ^ n * n !) by rw [pow_succ]; field_simp]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
open Finset
/-- The sum of `exp (l j)` over the `n = 2 m + 1` integers from `-m` to `m`. -/
theorem sum_centred_le {n m : ℕ} (hn : n = 2 * m + 1) (l : ℝ) :
    ∑ i ∈ range n, exp (l * ((i : ℝ) - m)) ≤ n * exp (n ^ 2 * l ^ 2 / 24) := by
  have tele : ∀ l : ℝ, (∑ i ∈ range n, exp (l * ((i : ℝ) - m))) * (2 * sinh (l / 2)) = 2 * sinh (l * n / 2) := by
    intro l
    have h := sum_range_sub (fun i : ℕ => exp (l * ((i : ℝ) - m - 1 / 2))) n
    rw [sum_mul]
    have e : ∀ i ∈ range n, exp (l * ((i : ℝ) - m)) * (2 * sinh (l / 2)) =
        exp (l * (((i + 1 : ℕ) : ℝ) - m - 1 / 2)) - exp (l * ((i : ℝ) - m - 1 / 2)) := by
      intro i _
      have h2 : 2 * sinh (l / 2) = exp (l / 2) - exp (-(l / 2)) := by rw [sinh_eq]; ring
      rw [h2, mul_sub, ← exp_add, ← exp_add]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [sum_congr rfl e, h]
    have hn' : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hn
    have e1 : l * ((n : ℝ) - m - 1 / 2) = l * n / 2 := by rw [hn']; ring
    have e2 : l * (((0 : ℕ) : ℝ) - m - 1 / 2) = -(l * n / 2) := by rw [hn']; push_cast; ring
    rw [e1, e2, sinh_eq]; ring
  have pos : ∀ l : ℝ, 0 < l → ∑ i ∈ range n, exp (l * ((i : ℝ) - m)) ≤ n * exp (n ^ 2 * l ^ 2 / 24) := by
    intro l hl
    have h1 : l / 2 ≤ sinh (l / 2) := Real.self_le_sinh_iff.2 (by linarith)
    have h2 := sinh_le_mul_exp (x := l * n / 2) (by positivity)
    have h3 := tele l
    have hS : 0 ≤ ∑ i ∈ range n, exp (l * ((i : ℝ) - m)) := sum_nonneg fun i _ => (exp_pos _).le
    have h4 : (∑ i ∈ range n, exp (l * ((i : ℝ) - m))) * l ≤ l * n * exp ((l * n / 2) ^ 2 / 6) := by nlinarith
    have h5 : (l * n / 2) ^ 2 / 6 = n ^ 2 * l ^ 2 / 24 := by ring
    rw [h5] at h4
    have := (mul_le_mul_iff_of_pos_right hl).1 (by linarith [h4] : (∑ i ∈ range n, exp (l * ((i : ℝ) - m))) * l ≤
      (n * exp (n ^ 2 * l ^ 2 / 24)) * l)
    exact this
  rcases lt_trichotomy l 0 with hl | hl | hl
  · have r := sum_range_reflect (fun i : ℕ => exp (l * ((i : ℝ) - m))) n
    have e : ∀ i ∈ range n, exp (l * (((n - 1 - i : ℕ) : ℝ) - m)) = exp (-l * ((i : ℝ) - m)) := by
      intro i hi
      rw [mem_range] at hi
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hn' : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hn
      rw [hn']; push_cast; ring
    rw [← r, sum_congr rfl e]
    have := pos (-l) (by linarith)
    rwa [neg_sq] at this
  · subst hl; simp
  · exact pos l hl
end Common.Subgaussian
