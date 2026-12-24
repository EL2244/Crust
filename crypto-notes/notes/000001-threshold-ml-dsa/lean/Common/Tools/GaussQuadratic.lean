import Common.Tools.Subgaussian
import Common.Tools.QuadraticBasis
/-! # The tail of a quadratic form of trace 0 in discrete Gaussian values

A bound in the manner of Hanson and Wright. A Gaussian of width `s` is one of width 2 times a Gaussian factor, which makes
the form nonnegative. The normalising sums cost the factor `1 + δ(2)` a coordinate. -/
noncomputable section
namespace Common.Subgaussian
open Classical Finset Real
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- The mass at width `s` is the mass at width 2 times a Gaussian factor, up to a constant. -/
theorem gauss_eq_two {s : ℝ} (hs : 0 < s) (z : ℤ) : gauss s 0 z =
    .ofReal (Gauss.theta 2 0 / Gauss.theta s 0) * gauss 2 0 z *
      .ofReal (exp ((1 / 4 - 1 / s ^ 2) * (z : ℝ) ^ 2 / 2)) := by
  have t2 := Gauss.theta_pos (show (0 : ℝ) < 2 by norm_num) 0
  have ts := Gauss.theta_pos hs 0
  rw [Gauss.gauss_apply hs.ne', Gauss.gauss_apply (by norm_num : (2 : ℝ) ≠ 0),
    ← ENNReal.ofReal_mul (div_nonneg t2.le ts.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg t2.le ts.le) (div_nonneg (Gauss.rho_pos _ _).le t2.le))]
  congr 1
  unfold Gauss.rho
  have key : ∀ a b c' : ℝ, a = b + c' → ∀ t2 ts : ℝ, t2 ≠ 0 → ts ≠ 0 → exp a / ts = t2 / ts * (exp b / t2) * exp c' := by
    intro a b c' h t2 ts h2 h3; rw [h, exp_add]; field_simp
  apply key _ _ _ _ _ _ t2.ne' ts.ne'
  have := hs.ne'
  field_simp; ring
theorem mean_pi_two {s : ℝ} (hs : 0 < s) (f : (ι → ℤ) → ℝ≥0∞) :
    mean (Subgaussian.pi fun _ : ι => gauss s 0) f = .ofReal ((Gauss.theta 2 0 / Gauss.theta s 0) ^ Fintype.card ι) *
      mean (Subgaussian.pi fun _ : ι => gauss 2 0) (fun x => .ofReal (exp ((1 / 4 - 1 / s ^ 2) * (∑ i, ((x i : ℤ) : ℝ) ^ 2) / 2)) * f x) := by
  have t2 := Gauss.theta_pos (show (0 : ℝ) < 2 by norm_num) 0
  have ts := Gauss.theta_pos hs 0
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [pi_apply, gauss_eq_two hs, prod_mul_distrib, prod_const, card_univ]
  rw [ENNReal.ofReal_pow (div_nonneg t2.le ts.le), mul_sum, sum_div, ofReal_exp_sum]
  ring

/-- The generating function of the form. -/
theorem quad_mgf (M : ι → ι → ℝ) {s L F l : ℝ} (hs : 3 ≤ s) (hl : 0 ≤ l) (row : ∀ i, ∑ j, |M i j| ≤ L)
    (col : ∀ j, ∑ i, |M i j| ≤ L) (frob : ∑ i, ∑ j, M i j ^ 2 ≤ F) (trace : ∑ i, M i i = 0) (h1 : 2 * l * s ^ 2 * L < 1) :
    mean (Subgaussian.pi fun _ : ι => gauss s 0) (fun x => .ofReal (exp (l * ∑ i, ∑ j, M i j * x i * x j))) ≤
      .ofReal ((1 + Gauss.delta 2) ^ Fintype.card ι * exp (l ^ 2 * s ^ 4 * F / (1 - 2 * l * s ^ 2 * L))) := by
  obtain ⟨e, μ, he, pars, form, htr, hsq, hμ⟩ := diagonal M row col
  have hs0 : 0 < s := by linarith
  have t2 := Gauss.theta_pos (show (0 : ℝ) < 2 by norm_num) 0
  have ts := Gauss.theta_pos hs0 0
  set c := 1 / 4 - 1 / s ^ 2 with hc
  set U := 2 * l * s ^ 2 * L with hU
  have hs2 : 9 ≤ s ^ 2 := by nlinarith
  have hc1 : 1 / s ^ 2 ≤ c := by
    rw [hc]; have : 2 / s ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have e2 : 2 / s ^ 2 = 1 / s ^ 2 + 1 / s ^ 2 := by ring
    linarith
  have hlm : ∀ k, 2 * l * |μ k| * s ^ 2 < 1 := fun k => by
    have := mul_le_mul_of_nonneg_left (hμ k) (by positivity : (0 : ℝ) ≤ 2 * l * s ^ 2); nlinarith
  have hlm' : ∀ k, 2 * l * μ k * s ^ 2 < 1 := fun k => lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self (μ k)) (by positivity : (0 : ℝ) ≤ 2 * l)) (by positivity : (0 : ℝ) ≤ s ^ 2)) (hlm k)
  set μ' : ι → ℝ := fun k => c + 2 * l * μ k
  have hμ0 : ∀ k, 0 ≤ μ' k := fun k => by
    have h2 := hlm k
    have : 2 * l * |μ k| < 1 / s ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
    have : -(2 * l * μ k) ≤ 2 * l * |μ k| := by nlinarith [neg_abs_le (μ k), le_abs_self (μ k)]
    simp only [μ']; linarith
  have hμ1 : ∀ k, 2 ^ 2 * μ' k < 1 := fun k => by
    have h2 := hlm k
    have : 2 * l * μ k * s ^ 2 < 1 := hlm' k
    have : 2 * l * μ k < 1 / s ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
    simp only [μ', hc]; nlinarith
  have hP := Proxy1.pi (ι := ι) (proxy_gauss (show (0 : ℝ) < 2 by norm_num))
  have hq := hP.quad he hμ0 hμ1
  rw [mean_pi_two hs0, ← hc]
  have key : ∀ x : ι → ℤ, ENNReal.ofReal (exp (c * (∑ i, ((x i : ℤ) : ℝ) ^ 2) / 2)) *
      .ofReal (exp (l * ∑ i, ∑ j, M i j * x i * x j)) =
      .ofReal (exp (∑ k, μ' k * (∑ i, e k i * ((x i : ℤ) : ℝ)) ^ 2 / 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, pars, form, mul_sum, sum_div, mul_sum, ← sum_add_distrib]
    congr 2; refine sum_congr rfl fun k _ => ?_; rw [show μ' k = c + 2 * l * μ k from rfl]; ring
  simp_rw [key]
  have hb : ∀ k, (√(1 - 2 ^ 2 * μ' k))⁻¹ = s / 2 * (√(1 - 2 * l * s ^ 2 * μ k))⁻¹ := fun k => by
    have e1 : 1 - 2 ^ 2 * μ' k = (2 / s) ^ 2 * (1 - 2 * l * s ^ 2 * μ k) := by simp only [μ', hc]; field_simp; ring
    have hpos : 0 ≤ 1 - 2 * l * s ^ 2 * μ k := by linarith [hlm' k]
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv, inv_div]
  calc ENNReal.ofReal ((Gauss.theta 2 0 / Gauss.theta s 0) ^ Fintype.card ι) *
        mean (Subgaussian.pi fun _ : ι => gauss 2 0) (fun x => .ofReal (exp (∑ k, μ' k * (∑ i, e k i * ((x i : ℤ) : ℝ)) ^ 2 / 2)))
      ≤ .ofReal ((Gauss.theta 2 0 / Gauss.theta s 0) ^ Fintype.card ι) *
        .ofReal (∏ k, (√(1 - 2 ^ 2 * μ' k))⁻¹) := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simp only [hb, prod_mul_distrib, prod_const, card_univ]
      rw [← mul_assoc, ← mul_pow]
      have hU1 : U < 1 := h1
      have hk : ∀ k, (√(1 - 2 * l * s ^ 2 * μ k))⁻¹ ≤ exp (2 * l * s ^ 2 * μ k / 2 + (2 * l * s ^ 2 * μ k) ^ 2 / (4 * (1 - U))) :=
        fun k => inv_sqrt_le (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * l * s ^ 2)]; exact mul_le_mul_of_nonneg_left (hμ k) (by positivity)) hU1
      have hprod : ∏ k, (√(1 - 2 * l * s ^ 2 * μ k))⁻¹ ≤ exp (l ^ 2 * s ^ 4 * F / (1 - U)) := by
        calc ∏ k, (√(1 - 2 * l * s ^ 2 * μ k))⁻¹
            ≤ ∏ k, exp (2 * l * s ^ 2 * μ k / 2 + (2 * l * s ^ 2 * μ k) ^ 2 / (4 * (1 - U))) :=
              prod_le_prod₀ (fun k _ => by positivity) fun k _ => hk k
          _ = exp (l * s ^ 2 * ∑ k, μ k + l ^ 2 * s ^ 4 * (∑ k, μ k ^ 2) / (1 - U)) := by
              rw [← exp_sum]; congr 1
              rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib]
              refine sum_congr rfl fun k _ => ?_
              have : (1 - U) ≠ 0 := by linarith
              field_simp; ring
          _ ≤ _ := by
              rw [htr, trace, mul_zero, zero_add]
              apply exp_le_exp.2
              apply div_le_div_of_nonneg_right _ (by linarith)
              exact mul_le_mul_of_nonneg_left (hsq.trans frob) (by positivity)
      have hth : Gauss.theta 2 0 / Gauss.theta s 0 * (s / 2) ≤ 1 + Gauss.delta 2 := by
        have u2 := (Gauss.theta_mem (a := 2) (s := 2) (by norm_num) le_rfl 0).2
        have hp : 0 < √(2 * π) := by positivity
        have us' := Gauss.le_theta_zero hs0
        rw [div_mul_eq_mul_div, div_le_iff₀ ts]
        calc Gauss.theta 2 0 * (s / 2) ≤ 2 * √(2 * π) * (1 + Gauss.delta 2) * (s / 2) := by gcongr
          _ = (1 + Gauss.delta 2) * (s * √(2 * π)) := by ring
          _ ≤ _ := by gcongr; linarith [Gauss.delta_nonneg 2]
      exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (div_nonneg t2.le ts.le) (by positivity)) hth _) hprod
        (by positivity) (pow_nonneg (by linarith [Gauss.delta_nonneg 2]) _)
/-- Both tails of the form. -/
theorem quad_tail (M : ι → ι → ℝ) {s L F l : ℝ} (T : ℝ) (hs : 3 ≤ s) (hl : 0 ≤ l) (row : ∀ i, ∑ j, |M i j| ≤ L)
    (col : ∀ j, ∑ i, |M i j| ≤ L) (frob : ∑ i, ∑ j, M i j ^ 2 ≤ F) (trace : ∑ i, M i i = 0) (h1 : 2 * l * s ^ 2 * L < 1) :
    mean (Subgaussian.pi fun _ : ι => gauss s 0) (fun x => if |∑ i, ∑ j, M i j * x i * x j| ≤ T then 0 else 1) ≤
      .ofReal (2 * (1 + Gauss.delta 2) ^ Fintype.card ι *
        exp (-(l * T) + l ^ 2 * s ^ 4 * F / (1 - 2 * l * s ^ 2 * L))) := by
  set P := Subgaussian.pi fun _ : ι => gauss s 0
  have hpos := quad_mgf M hs hl row col frob trace h1
  have hneg := quad_mgf (fun i j => -M i j) hs hl (by simpa only [abs_neg] using row) (by simpa only [abs_neg] using col)
    (by simpa only [neg_sq] using frob) (by simp only [sum_neg_distrib, trace, neg_zero]) h1
  set Q : (ι → ℤ) → ℝ := fun x => ∑ i, ∑ j, M i j * x i * x j
  have hQ : ∀ x : ι → ℤ, ∑ i, ∑ j, -M i j * (x i : ℝ) * x j = -Q x := fun x => by
    simp only [Q, neg_mul, sum_neg_distrib]
  simp only [hQ] at hneg
  have split : ∀ x, (if |Q x| ≤ T then (0 : ℝ≥0∞) else 1) ≤
      (if Q x ≤ T then 0 else 1) + (if -Q x ≤ T then 0 else 1) := fun x => by
    by_cases h : |Q x| ≤ T
    · rw [if_pos h]; exact zero_le
    · rw [if_neg h]; rcases le_or_gt (Q x) T with h2 | h2
      · have h3 : ¬ (-Q x ≤ T) := fun h3 => h (abs_le.2 ⟨by linarith, h2⟩)
        rw [if_neg h3]; exact le_add_self
      · rw [if_neg (not_le.2 h2)]; exact le_self_add
  calc mean P (fun x => if |Q x| ≤ T then 0 else 1)
      ≤ mean P (fun x => if Q x ≤ T then 0 else 1) + mean P (fun x => if -Q x ≤ T then 0 else 1) := by
        rw [← mean_add]; exact mean_mono P fun x _ => split x
    _ ≤ .ofReal (exp (-(l * T))) * mean P (fun x => .ofReal (exp (l * Q x))) +
        .ofReal (exp (-(l * T))) * mean P (fun x => .ofReal (exp (l * -Q x))) :=
        add_le_add (markov P Q hl T) (markov P (fun x => -Q x) hl T)
    _ ≤ .ofReal (exp (-(l * T))) * .ofReal ((1 + Gauss.delta 2) ^ Fintype.card ι *
          exp (l ^ 2 * s ^ 4 * F / (1 - 2 * l * s ^ 2 * L))) +
        .ofReal (exp (-(l * T))) * .ofReal ((1 + Gauss.delta 2) ^ Fintype.card ι *
          exp (l ^ 2 * s ^ 4 * F / (1 - 2 * l * s ^ 2 * L))) := by gcongr
    _ = _ := by
        have hd : 0 ≤ 1 + Gauss.delta 2 := by linarith [Gauss.delta_nonneg 2]
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [exp_add]; ring
end Common.Subgaussian
