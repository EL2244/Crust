import LowerBounds.Reject.Masked.Proof.Defs
/-! # Inverse moments of real order

We write `Γ(j) Q^(-j)` as an integral of `t^(j-1) exp(-t Q)`, take the mean, and split the integral by Hölder's
inequality. Each factor is a Beta integral, and `Γ(x + j) ≥ x^j Γ(x)` for `j ≥ 1` bounds it. -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Inverse

theorem gamma_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * exp (-(r * t))) = ENNReal.ofReal ((1 / r) ^ a * Gamma a) := by
  have e := integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hg := Gamma_pos_of_pos ha
  have hi : IntegrableOn (fun t : ℝ => t ^ (a - 1) * exp (-(r * t))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [e]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun t (ht : 0 < t) => by positivity)), e]

/-- The Gamma function grows by at least `x^j` from `x` to `x + j`. -/
theorem gamma_growth {x j : ℝ} (hx : 0 < x) (hj : 1 ≤ j) : x ^ j * Gamma x ≤ Gamma (x + j) := by
  have h0 := Gamma_pos_of_pos hx
  have h1 := Gamma_pos_of_pos (show 0 < x + j by linarith)
  have hj0 : 0 < j := by linarith
  have h := convexOn_log_Gamma.secant_mono (a := x) (x := x + 1) (y := x + j) hx (show 0 < x + 1 by linarith)
    (show 0 < x + j by linarith) (by linarith) (by linarith) (by linarith)
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  rw [Gamma_add_one hx.ne', log_mul hx.ne' h0.ne', add_sub_cancel_right, le_div_iff₀ hj0] at h
  rw [← log_le_log_iff (by positivity) h1, log_mul (by positivity) h0.ne', log_rpow hx]
  linarith

theorem beta_le {A j p : ℝ} (hA : 0 < A) (hj : 1 ≤ j) (hp : j < p) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (j - 1) * (1 + A * t) ^ (-p)) ≤
      ENNReal.ofReal (Gamma j * (1 / (A * (p - j))) ^ j) := by
  have hj0 : 0 < j := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 0 < p - j := sub_pos.2 hp
  have g1 := Gamma_pos_of_pos hj0
  have g2 := Gamma_pos_of_pos hp0
  have g3 := Gamma_pos_of_pos hq
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 g2).ne' ENNReal.ofReal_ne_top).1 ?_
  calc ENNReal.ofReal (Gamma p) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (j - 1) * (1 + A * t) ^ (-p))
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (j - 1) * (s ^ (p - 1) * exp (-((1 + A * t) * s)))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hb : 0 < 1 + A * t := by positivity
        simp_rw [ENNReal.ofReal_mul (rpow_nonneg ht.le _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gamma_integral hp0 hb, one_div, inv_rpow hb.le,
          ← rpow_neg hb.le, ENNReal.ofReal_mul (rpow_nonneg hb.le _)]
        ring
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (j - 1) * (s ^ (p - 1) * exp (-((1 + A * t) * s)))) :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((1 / A) ^ j * Gamma j) * ENNReal.ofReal (s ^ (p - j - 1) * exp (-(1 * s))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
        have e : ∀ t : ℝ, t ^ (j - 1) * (s ^ (p - 1) * exp (-((1 + A * t) * s))) =
            s ^ (p - 1) * exp (-s) * (t ^ (j - 1) * exp (-(A * s * t))) := fun t => by
          rw [show -((1 + A * t) * s) = -s + -(A * s * t) by ring, exp_add]; ring
        simp_rw [e, ENNReal.ofReal_mul (show 0 ≤ s ^ (p - 1) * exp (-s) by positivity)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gamma_integral hj0 (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show 1 / (A * s) = 1 / A * s⁻¹ by field_simp, mul_rpow (by positivity) (by positivity), inv_rpow hs.le,
          ← rpow_neg hs.le, show p - j - 1 = p - 1 + -j by ring, rpow_add hs, one_mul]
        ring
    _ = ENNReal.ofReal ((1 / A) ^ j * Gamma j * Gamma (p - j)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gamma_integral hq one_pos, ← ENNReal.ofReal_mul (by positivity)]
        simp
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul g2.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := gamma_growth hq hj
        rw [sub_add_cancel] at h
        have hx : 0 < (p - j) ^ j := rpow_pos_of_pos hq _
        rw [show 1 / (A * (p - j)) = 1 / A * (p - j)⁻¹ by field_simp, mul_rpow (by positivity) (by positivity),
          inv_rpow hq.le]
        have h' : Gamma (p - j) ≤ Gamma p * ((p - j) ^ j)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hx]; linarith
        have := mul_le_mul_of_nonneg_left h' (show 0 ≤ (1 / A) ^ j * Gamma j by positivity)
        linarith

theorem inv_le_laplace {j q : ℝ} (hj : 1 ≤ j) (hq : 0 ≤ q) : ENNReal.ofReal (Gamma j) * ENNReal.ofReal q ^ (-j) ≤
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (j - 1) * exp (-(q * t))) := by
  have hj0 : 0 < j := by linarith
  rcases hq.eq_or_lt with rfl | hq
  · refine le_top.trans ?_
    calc ⊤ = ∫⁻ _ in Ioi (1 : ℝ), 1 := by simp
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (j - 1) * exp (-(0 * t))) :=
        setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) => by
          simpa using ENNReal.one_le_ofReal.2 (one_le_rpow ht.le (sub_nonneg.2 hj))
      _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
  rw [gamma_integral hj0 hq, ENNReal.ofReal_rpow_of_pos hq, ← ENNReal.ofReal_mul (Gamma_pos_of_pos hj0).le, one_div,
    inv_rpow hq.le, ← rpow_neg hq.le, mul_comm]

end Inverse

theorem inverse_holds : Inverse := by
  intro Z ι _ _ μ _ Q A w a j hm h0 hj hA hw0 hw1 hwa hpos hL
  have hj0 : 0 < j := by linarith
  have hg := Gamma_pos_of_pos hj0
  obtain ⟨r₀, -⟩ := Finset.nonempty_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have ha : 0 ≤ a := (mul_nonneg hj0.le (hw0 r₀)).trans (hwa r₀).le
  let f : ι → ℝ → ℝ≥0∞ := fun r t => ENNReal.ofReal (t ^ (j - 1) * (1 + A r * t) ^ (-(a / w r)))
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hg).ne' ENNReal.ofReal_ne_top).1 ?_
  have hq : ∀ r, 0 ≤ w r / (A r * (a - j * w r)) := fun r => by
    have := hA r; have := sub_pos.2 (hwa r); have := hw0 r; positivity
  calc ENNReal.ofReal (Gamma j) * ∫⁻ z, ENNReal.ofReal (Q z) ^ (-j) ∂μ
      ≤ ∫⁻ z, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (j - 1) * exp (-(Q z * t))) ∂volume ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun z => Inverse.inv_le_laplace hj (h0 z)
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (t ^ (j - 1) * exp (-(Q z * t))) ∂μ :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∏ r, f r t ^ w r := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        have hi : Integrable (fun z => exp (-(Q z * t))) μ :=
          (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
            exact mul_nonneg (h0 z) ht0.le)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun z => by positivity),
          integral_const_mul]
        refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL t ht0.le) (by positivity))).trans ?_
        have hb : ∀ r, 1 ≤ 1 + A r * t := fun r => le_add_of_nonneg_right (mul_nonneg (hA r) ht0.le)
        have hb0 : ∀ r, 0 < 1 + A r * t := fun r => zero_lt_one.trans_le (hb r)
        have e : t ^ (j - 1) = ∏ r, (t ^ (j - 1)) ^ w r := by rw [← rpow_sum_of_pos (by positivity), hw1, rpow_one]
        rw [e, ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun r _ => by have := hb0 r; positivity]
        refine Finset.prod_le_prod' fun r _ => ?_
        have := hb0 r
        rcases (hw0 r).eq_or_lt with h1 | h1
        · rw [← h1, ENNReal.rpow_zero, rpow_zero, one_mul, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (rpow_le_one_of_one_le_of_nonpos (hb r) (neg_nonpos.2 ha))
        · simp only [f]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h1.le, mul_rpow (by positivity) (by positivity),
            ← rpow_mul this.le, neg_mul, div_mul_cancel₀ _ h1.ne']
    _ ≤ ∏ r, (∫⁻ t in Ioi (0 : ℝ), f r t) ^ w r :=
        ENNReal.lintegral_prod_norm_pow_le _ (fun r _ => Measurable.aemeasurable (by simp only [f]; fun_prop))
          hw1 fun r _ => hw0 r
    _ ≤ ∏ r, ENNReal.ofReal ((Gamma j * (w r / (A r * (a - j * w r))) ^ j) ^ w r) := by
        refine Finset.prod_le_prod' fun r _ => ?_
        rcases (hw0 r).eq_or_lt with h1 | h1
        · rw [← h1]; simp
        have hA' := hpos r h1
        have hn := sub_pos.2 (hwa r)
        have := hq r
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) h1.le]
        refine ENNReal.rpow_le_rpow ((Inverse.beta_le hA' hj ((lt_div_iff₀ h1).2 (hwa r))).trans (le_of_eq ?_)) h1.le
        congr 3; field_simp
    _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => by have := hq r; positivity, ← ENNReal.ofReal_mul hg.le]
        congr 1
        have : ∀ r, (Gamma j * (w r / (A r * (a - j * w r))) ^ j) ^ w r =
            Gamma j ^ w r * ((w r / (A r * (a - j * w r))) ^ w r) ^ j := fun r => by
          have := hq r
          rw [mul_rpow hg.le (by positivity), ← rpow_mul this, ← rpow_mul this, mul_comm (w r)]
        simp_rw [this]
        rw [Finset.prod_mul_distrib, ← rpow_sum_of_pos hg, hw1, rpow_one,
          Real.finsetProd_rpow _ _ (fun r _ => rpow_nonneg (hq r) _)]

end LowerBounds.Reject.Masked
