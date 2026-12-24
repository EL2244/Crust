import Common.Tools.ChallengeMomentBase

/-! # The exponential moment of |c(ζ)|² for a uniform ternary challenge -/

open Finset

-- This style linter unfolds the type of a membership hypothesis in `ball w` and overflows; it checks names only.
set_option linter.constructorNameAsVariable false

namespace Common.Challenge

/-- c(ζ), read as a vector of ℝ², is sub-Gaussian with variance proxy w/2 per coordinate. -/
theorem subgaussian_ball (w : ℕ) {ζ : ℂ} (hζ : ζ ^ 256 = -1) (g1 g2 : ℝ) :
    ∑ c ∈ ball w, Real.exp (g1 * (evalAt c ζ).re + g2 * (evalAt c ζ).im) ≤
      (ball w).card * Real.exp (w * (g1 ^ 2 + g2 ^ 2) / 4) := by
  have h1 : ∀ c : Fin 256 → ℤ, g1 * (evalAt c ζ).re + g2 * (evalAt c ζ).im =
      ∑ k : Fin 256, (c k : ℝ) * (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) := by
    intro c
    rw [evalAt, Complex.re_sum, Complex.im_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
    ring
  simp_rw [h1]
  rw [sum_ball_exp, card_ball]
  have h2 := esymm_le (fun k : Fin 256 => Real.cosh (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im))
    univ (fun k _ => (Real.cosh_pos _).le) w (Real.exp ((g1 ^ 2 + g2 ^ 2) / 4)) (Real.exp_pos _).le
    (by simpa using sum_cosh_le hζ g1 g2)
  rw [card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at h2
  have h3 : (w : ℝ) * ((g1 ^ 2 + g2 ^ 2) / 4) = w * (g1 ^ 2 + g2 ^ 2) / 4 := by ring
  rw [h3] at h2
  push_cast
  have h4 : (0 : ℝ) ≤ 2 ^ w := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

/-! ## Step 4: Gaussian linearisation -/

open MeasureTheory in
/-- One real dimension of "exp(x|v|^2)=E_g exp(sqrt(2x)<g,v>)" followed by
"E_g exp(tau x|g|^2/2)=1/(1-tau x)". -/
theorem gauss_lin {α : Type*} (B : Finset α) (k a : α → ℝ) (K s : ℝ) (hs : s < 1)
    (h : ∀ g : ℝ, ∑ c ∈ B, k c * Real.exp (g * a c) ≤ K * Real.exp (s * g ^ 2 / 2)) :
    ∑ c ∈ B, k c * Real.exp (a c ^ 2 / 2) ≤ K / √(1 - s) := by
  have hb : (0 : ℝ) < (1 - s) / 2 := by linarith
  have hint : ∀ c, Integrable fun g : ℝ =>
      k c * Real.exp (a c ^ 2 / 2) * Real.exp (-(1 / 2) * (g - a c) ^ 2) := fun c =>
    ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_sub_right (a c)).const_mul _
  have hval : ∀ c, ∫ g : ℝ, k c * Real.exp (a c ^ 2 / 2) * Real.exp (-(1 / 2) * (g - a c) ^ 2) =
      k c * Real.exp (a c ^ 2 / 2) * √(Real.pi / (1 / 2)) := by
    intro c
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun g : ℝ => Real.exp (-(1 / 2) * g ^ 2)) (a c), integral_gaussian]
  have hpt : ∀ g : ℝ, ∑ c ∈ B, k c * Real.exp (a c ^ 2 / 2) * Real.exp (-(1 / 2) * (g - a c) ^ 2) ≤
      K * Real.exp (-((1 - s) / 2) * g ^ 2) := by
    intro g
    have e1 : ∀ c, k c * Real.exp (a c ^ 2 / 2) * Real.exp (-(1 / 2) * (g - a c) ^ 2) =
        k c * Real.exp (g * a c) * Real.exp (-(g ^ 2 / 2)) := by
      intro c
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have e2 : K * Real.exp (-((1 - s) / 2) * g ^ 2) =
        K * Real.exp (s * g ^ 2 / 2) * Real.exp (-(g ^ 2 / 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    simp_rw [e1]
    rw [← sum_mul, e2]
    exact mul_le_mul_of_nonneg_right (h g) (Real.exp_pos _).le
  have hmono := integral_mono (integrable_finsetSum B fun c _ => hint c)
    ((integrable_exp_neg_mul_sq hb).const_mul K) hpt
  rw [integral_finsetSum B fun c _ => hint c, integral_const_mul, integral_gaussian] at hmono
  simp_rw [hval] at hmono
  rw [← sum_mul] at hmono
  have hp : 0 < √(Real.pi / (1 / 2)) := Real.sqrt_pos.2 (by positivity)
  have hq : √(Real.pi / ((1 - s) / 2)) = √(Real.pi / (1 / 2)) / √(1 - s) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    have : (1 - s) ≠ 0 := by linarith
    field_simp
  rw [hq] at hmono
  have : K * (√(Real.pi / (1 / 2)) / √(1 - s)) = K / √(1 - s) * √(Real.pi / (1 / 2)) := by ring
  rw [this] at hmono
  exact le_of_mul_le_mul_right hmono hp

/-! ## The moment bound -/

/-- For `c` uniform among ternary polynomials of weight `w`, each root `ζ` of `X^256 + 1` and `0 ≤ x < 1/w`:
`E exp(x |c(ζ)|²) ≤ 1/(1 - w x)`. -/
theorem mgf_ball (w : ℕ) (hw : w ≤ 256) (ζ : ℂ) (hζ : ζ ^ 256 = -1) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : w * x < 1) :
    (∑ c ∈ ball w, Real.exp (x * spec c ζ)) / (ball w).card ≤ 1 / (1 - w * x) := by
  set r : ℝ := √(2 * x) with hr
  have hr2 : r ^ 2 = 2 * x := Real.sq_sqrt (by positivity)
  set N : ℝ := ((ball w).card : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast card_pos.2 (ball_nonempty hw)
  have hsq : 0 < √(1 - w * x) := Real.sqrt_pos.2 (by linarith)
  have step1 : ∀ g2 : ℝ, ∑ c ∈ ball w, Real.exp (g2 * (r * (evalAt c ζ).im)) *
      Real.exp ((r * (evalAt c ζ).re) ^ 2 / 2) ≤
        N * Real.exp (w * x * g2 ^ 2 / 2) / √(1 - w * x) := by
    intro g2
    refine gauss_lin (ball w) _ _ _ (w * x) hx fun g1 => ?_
    have := subgaussian_ball w hζ (g1 * r) (g2 * r)
    have e1 : ∀ c, Real.exp (g2 * (r * (evalAt c ζ).im)) * Real.exp (g1 * (r * (evalAt c ζ).re)) =
        Real.exp (g1 * r * (evalAt c ζ).re + g2 * r * (evalAt c ζ).im) := by
      intro c; rw [← Real.exp_add]; congr 1; ring
    have e2 : N * Real.exp (w * x * g2 ^ 2 / 2) * Real.exp (w * x * g1 ^ 2 / 2) =
        N * Real.exp (w * ((g1 * r) ^ 2 + (g2 * r) ^ 2) / 4) := by
      rw [mul_assoc, ← Real.exp_add, mul_pow, mul_pow, hr2]; congr 2; ring
    simp_rw [e1]
    rw [e2]
    exact this
  have step2 := gauss_lin (ball w) (fun c => Real.exp ((r * (evalAt c ζ).re) ^ 2 / 2))
    (fun c => r * (evalAt c ζ).im) (N / √(1 - w * x)) (w * x) hx (fun g2 => by
      have := step1 g2
      simp_rw [mul_comm (Real.exp (g2 * _))] at this
      refine this.trans (le_of_eq ?_)
      ring)
  have e3 : ∀ c, Real.exp ((r * (evalAt c ζ).re) ^ 2 / 2) * Real.exp ((r * (evalAt c ζ).im) ^ 2 / 2) =
      Real.exp (x * spec c ζ) := by
    intro c
    rw [← Real.exp_add, spec, Complex.sq_norm, Complex.normSq_apply, mul_pow, mul_pow, hr2]
    congr 1; ring
  simp_rw [e3] at step2
  rw [div_div, Real.mul_self_sqrt (by linarith)] at step2
  rw [div_le_iff₀ hNpos]
  refine step2.trans (le_of_eq ?_)
  ring

/-! ## Controls and non-vacuity -/

theorem sum_ball_cross (w : ℕ) {k l : Fin 256} (hkl : k ≠ l) :
    ∑ c ∈ ball w, (c k : ℝ) * (c l : ℝ) = 0 := by
  have h := sum_ball_prod w fun i j => (if i = k then (j : ℝ) else 1) * (if i = l then (j : ℝ) else 1)
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true] at h
  rw [h]
  refine sum_eq_zero fun S _ => prod_eq_zero (mem_univ k) ?_
  by_cases hk : k ∈ S <;> simp [hk, hkl]

theorem sum_sq_coeff {w : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball w) :
    ∑ k, (c k : ℝ) * (c k : ℝ) = w := by
  rw [mem_ball, weight] at hc
  rw [← hc.2, card_filter]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rcases hc.1 k with h | h | h <;> simp [h]

/-- The mean of |c(ζ)|² is exactly w. -/
theorem mean_spec (w : ℕ) {ζ : ℂ} (hζ : ζ ^ 256 = -1) :
    ∑ c ∈ ball w, spec c ζ = (ball w).card * w := by
  have h1 : ∀ c : Fin 256 → ℤ, spec c ζ = ∑ k : Fin 256, ∑ l : Fin 256, (c k : ℝ) * (c l : ℝ) *
      ((ζ ^ (k : ℕ)).re * (ζ ^ (l : ℕ)).re + (ζ ^ (k : ℕ)).im * (ζ ^ (l : ℕ)).im) := by
    intro c
    rw [spec, Complex.sq_norm, Complex.normSq_apply, evalAt, Complex.re_sum, Complex.im_sum,
      sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
    ring
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ k : Fin 256, ∑ c ∈ ball w, ∑ l : Fin 256, (c k : ℝ) * (c l : ℝ) *
      ((ζ ^ (k : ℕ)).re * (ζ ^ (l : ℕ)).re + (ζ ^ (k : ℕ)).im * (ζ ^ (l : ℕ)).im) =
      ∑ c ∈ ball w, (c k : ℝ) * (c k : ℝ) := by
    intro k
    rw [sum_comm, sum_eq_single k]
    · have := re_sq_add_im_sq_root hζ k
      rw [sq, sq] at this
      rw [this]
      simp only [mul_one]
    · intro l _ hl
      rw [← sum_mul, sum_ball_cross w (Ne.symm hl), zero_mul]
    · intro h; exact absurd (mem_univ k) h
  simp_rw [h2]
  have h3 : ∀ c ∈ ball w, ∑ k, (c k : ℝ) * (c k : ℝ) = w := fun c => sum_sq_coeff
  rw [sum_comm, sum_congr rfl h3, sum_const, nsmul_eq_mul]

/-- A matching lower bound: 1 + w x ≤ E exp(x|c(ζ)|²), so the bound is tight to first order in x. -/
theorem mgf_ball_lower (w : ℕ) (hw : w ≤ 256) (ζ : ℂ) (hζ : ζ ^ 256 = -1) (x : ℝ) :
    1 + w * x ≤ (∑ c ∈ ball w, Real.exp (x * spec c ζ)) / (ball w).card := by
  have hN : (0 : ℝ) < (ball w).card := by exact_mod_cast card_pos.2 (ball_nonempty hw)
  rw [le_div_iff₀ hN]
  have h : ∑ c ∈ ball w, (x * spec c ζ + 1) ≤ ∑ c ∈ ball w, Real.exp (x * spec c ζ) :=
    sum_le_sum fun c _ => Real.add_one_le_exp _
  rw [sum_add_distrib, ← mul_sum, mean_spec w hζ, sum_const, nsmul_eq_mul] at h
  linarith

/-- Control: the bound is false with 1 in place of 1/(1 - τ x), at τ = 49 and x = 1/98. -/
theorem control_bound_one (ζ : ℂ) (hζ : ζ ^ 256 = -1) :
    ¬ (∑ c ∈ ball 49, Real.exp (1 / 98 * spec c ζ)) / (ball 49).card ≤ 1 := by
  have := mgf_ball_lower 49 (by norm_num) ζ hζ (1 / 98)
  push_cast at this
  intro h
  linarith

/-- Control: the bound is false with τ/2 in place of τ, at τ = 49 and x = 1/98. -/
theorem control_half_tau (ζ : ℂ) (hζ : ζ ^ 256 = -1) :
    ¬ (∑ c ∈ ball 49, Real.exp (1 / 98 * spec c ζ)) / (ball 49).card ≤ 1 / (1 - 49 / 2 * (1 / 98)) := by
  have := mgf_ball_lower 49 (by norm_num) ζ hζ (1 / 98)
  push_cast at this
  have e : (1 : ℝ) / (1 - 49 / 2 * (1 / 98)) = 4 / 3 := by norm_num
  rw [e]
  intro h
  linarith

/-- Non-vacuity: exp(iπ/256) is a root of X^256 + 1. -/
theorem exists_root : (Complex.exp (Real.pi * Complex.I / 256)) ^ 256 = -1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring


end Common.Challenge

