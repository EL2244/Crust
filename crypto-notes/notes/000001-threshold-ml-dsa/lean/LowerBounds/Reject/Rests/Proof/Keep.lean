import LowerBounds.Reject.Rests.Proof.KeepMix
import LowerBounds.Reject.Masked.Proof.Laplace
/-! # The mean of `u` at the length of a linear image -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real
open LowerBounds.Reject.Masked Point
open scoped ENNReal

namespace Keep

/-- The Laplace transform of a gamma variable. -/
theorem gamma_decay {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (exp (-(t * x))) ∂gammaMeasure a r = ENNReal.ofReal ((1 + t / r) ^ (-a)) := by
  have hrt : 0 < r + t := by positivity
  have m : ∀ r, Measurable (gammaPDF a r) := fun r => (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (m r) (by fun_prop), ← mul_one (ENNReal.ofReal _),
    ← lintegral_gammaPDF_eq_one ha hrt, ← lintegral_const_mul _ (m _)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gammaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold gammaPDFReal
  split_ifs
  · rw [show 1 + t / r = (r + t) / r by field_simp, rpow_neg (by positivity), div_rpow hrt.le hr.le, mul_assoc, ← exp_add,
      show -(r * x) + -(t * x) = -((r + t) * x) by ring]
    have := (rpow_pos_of_pos hrt a).ne'
    field_simp
  · simp

theorem gamma_nonneg (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  rw [gammaMeasure, ae_withDensity_iff (f := gammaPDF a r) (measurable_gammaPDFReal a r).ennreal_ofReal]
  exact ae_of_all _ fun x hx => not_lt.1 fun h => hx (gammaPDF_of_neg h)

/-- The number `U` as a mixture of gamma transforms. -/
theorem kept_rates {K m ς : ℝ} (hK : 0 ≤ K) (hm : 0 < m) (hς : 0 < ς) : ENNReal.ofReal (kept K m ς) =
    ENNReal.ofReal (1 / tail K ^ 2) * ∫⁻ q, ENNReal.ofReal ((1 + 2 * rate q * (ς * m)) ^ (-(1 / (2 * ς))))
      ∂((upper K).prod (upper K)).prod fold2 := by
  have ha : 0 < 1 / (2 * ς) := by positivity
  have hr : 0 < 1 / (2 * ς * m) := by positivity
  have := isProbabilityMeasure_gammaMeasure ha hr
  have mk : Measurable fun t : ℝ => keep K √t := (measurable_keep K).comp (by fun_prop)
  have hq : Measurable fun p : ℝ × (ℝ × ℝ) × ℝ => ENNReal.ofReal (exp (-(rate p.2 * √p.1 ^ 2))) :=
    ((measurable_rate.comp measurable_snd).mul (by fun_prop)).neg.exp.ennreal_ofReal
  rw [kept, ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound mk.aestronglyMeasurable 1 (ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (keep_nonneg _ _)]; exact keep_le_one (sqrt_nonneg t))) (ae_of_all _ fun t => keep_nonneg _ _)]
  simp only [keep_rates hK (sqrt_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hq.aemeasurable]
  congr 1
  refine lintegral_congr fun q => ?_
  rw [lintegral_congr_ae ((gamma_nonneg _ _).mono fun t ht => by simp only [sq_sqrt ht]; rfl),
    gamma_decay ha hr (rate_nonneg q)]
  congr 3; field_simp

/-- The number `U` falls as the mean rises. -/
theorem kept_anti {K m m' ς : ℝ} (hK : 0 ≤ K) (hm : 0 < m) (h : m ≤ m') (hς : 0 < ς) :
    ENNReal.ofReal (kept K m' ς) ≤ ENNReal.ofReal (kept K m ς) := by
  rw [kept_rates hK hm hς, kept_rates hK (hm.trans_le h) hς]
  refine mul_le_mul_right (lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_) _
  have := rate_nonneg q
  exact rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.2 (by positivity))

end Keep
open Keep

theorem keepMean_holds : KeepMean := by
  intro α γ _ _ L K m ς hK hm hς hf hl
  have h0 : 0 < frob L := hm.trans_le hf
  refine le_trans ?_ (kept_anti hK hm hf hς)
  have hq : Measurable fun p : Euc α × (ℝ × ℝ) × ℝ => ENNReal.ofReal (exp (-(rate p.2 * ‖L p.1‖ ^ 2))) :=
    ((measurable_rate.comp measurable_snd).mul (by fun_prop)).neg.exp.ennreal_ofReal
  simp only [keep_rates hK (norm_nonneg _)]
  rw [kept_rates hK h0 hς, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hq.aemeasurable]
  refine mul_le_mul_right (lintegral_mono fun q => ?_) _
  rw [← ofReal_integral_eq_lintegral_ofReal (Laplace.integrable_decay L (rate_nonneg q)) (ae_of_all _ fun _ => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((Laplace.decay_le L (by positivity) hl (rate_nonneg q)).trans_eq ?_)
  congr 2; field_simp

end LowerBounds.Reject.Rests
