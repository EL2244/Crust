import LowerBounds.Reject.Lift.Statement
/-! # Proofs: the mean on a pass is at most a tail mean

By the layer-cake formula, `E[(Z - q)⁺; pass]` is the integral over `t > 0` of `Pr[pass, Z > q + t]`, and each such term
is at most `r Pr[pass] Pr[Z > q + t]`. -/
namespace LowerBounds.Reject.Lift
open MeasureTheory Set

theorem above_eq (q t : ℝ) (ht : 0 < t) : {z : ℝ | t < max (z - q) 0} = Ioi (q + t) := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_Ioi, lt_max_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (not_lt.2 ht.le)
  · intro h; left; linarith

theorem posPart_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℝ) (h : Integrable id μ) :
    Integrable (fun z => max (z - q) 0) μ :=
  (h.sub (integrable_const q)).pos_part

theorem tailMean_holds : TailMean := by
  intro μ ν _ _ r q hr hμ hν hcut
  set p := (ν univ).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hrp : 0 ≤ r * p := mul_nonneg hr hp0
  set f : ℝ → ℝ := fun z => max (z - q) 0 with hf
  have fnn : ∀ z, 0 ≤ f z := fun z => le_max_right _ _
  have fmeas : Measurable f := (measurable_id.sub_const q).max measurable_const
  have ifν := posPart_integrable ν q hν
  have ifμ := posPart_integrable μ q hμ
  -- The layer cake in the extended reals.
  have key : ∫⁻ z, ENNReal.ofReal (f z) ∂ν ≤ ENNReal.ofReal (r * p) * ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
    rw [lintegral_eq_lintegral_meas_lt ν (Filter.Eventually.of_forall fnn) fmeas.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall fnn) fmeas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [above_eq q t ht]
    have h1 := hcut (q + t)
    calc ν (Ioi (q + t)) = ENNReal.ofReal (ν (Ioi (q + t))).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (r * p * (μ (Ioi (q + t))).toReal) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (r * p) * μ (Ioi (q + t)) := by
        rw [ENNReal.ofReal_mul hrp, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hν' : ∫ z, f z ∂ν = (∫⁻ z, ENNReal.ofReal (f z) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fnn) ifν.aestronglyMeasurable
  have hμ' : ∫ z, f z ∂μ = (∫⁻ z, ENNReal.ofReal (f z) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fnn) ifμ.aestronglyMeasurable
  have hfin : ENNReal.ofReal (r * p) * ∫⁻ z, ENNReal.ofReal (f z) ∂μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ifμ.lintegral_lt_top.ne
  have step : ∫ z, f z ∂ν ≤ r * p * ∫ z, f z ∂μ := by
    rw [hν', hμ']
    calc _ ≤ (ENNReal.ofReal (r * p) * ∫⁻ z, ENNReal.ofReal (f z) ∂μ).toReal := ENNReal.toReal_mono hfin key
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrp]
  have split : ∫ z, z ∂ν = ∫ z, (z - q) ∂ν + q * p := by
    have := integral_sub hν (integrable_const q)
    simp only [id, integral_const, smul_eq_mul] at this
    rw [this, Measure.real]; ring
  have low : ∫ z, (z - q) ∂ν ≤ ∫ z, f z ∂ν :=
    integral_mono (hν.sub (integrable_const q)) ifν fun z => le_max_left _ _
  rw [split]
  calc ∫ z, (z - q) ∂ν + q * p ≤ r * p * ∫ z, f z ∂μ + q * p := by linarith
    _ = p * (q + r * ∫ z, max (z - q) 0 ∂μ) := by ring

/-- The mean of `Z - x` above `x` is `E[(Z - x)⁺]`, and it is positive when `Pr[Z > x] > 0`. -/
theorem excess (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (hμ : Integrable id μ) :
    ∫ z, max (z - x) 0 ∂μ = (∫ z in Ioi x, z ∂μ) - x * (μ (Ioi x)).toReal := by
  have e : (fun z => max (z - x) 0) = (Ioi x).indicator fun z => z - x := by
    funext z
    by_cases h : x < z
    · rw [indicator_of_mem (mem_Ioi.2 h), max_eq_left (by linarith)]
    · rw [indicator_of_notMem (fun h' => h (mem_Ioi.1 h')), max_eq_right (by linarith)]
  rw [e, integral_indicator measurableSet_Ioi,
    integral_sub (f := fun z : ℝ => z) (g := fun _ => x) hμ.integrableOn (integrableOn_const (measure_ne_top _ _)),
    setIntegral_const, smul_eq_mul, Measure.real]
  ring

theorem excess_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (hμ : Integrable id μ)
    (hx : 0 < (μ (Ioi x)).toReal) : 0 < ∫ z in Ioi x, (z - x) ∂μ := by
  have hfi : IntegrableOn (fun z => z - x) (Ioi x) μ :=
    (hμ.sub (integrable_const x)).integrableOn
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz => sub_nonneg.2 (le_of_lt hz)) hfi]
  have hs : (Function.support fun z => z - x) ∩ Ioi x = Ioi x := by
    ext z; simp only [mem_inter_iff, Function.mem_support, mem_Ioi, ne_eq, sub_eq_zero]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨ne_of_gt h, h⟩
  rw [hs]
  exact (ENNReal.toReal_pos_iff.1 hx).1

theorem cutLifts_holds : CutLifts := by
  intro μ ν _ _ r x hr hμ hν hx hp hmean hcut
  set m := (μ (Ioi x)).toReal
  set p := (ν univ).toReal
  set I := ∫ z in Ioi x, z ∂μ
  have tm := tailMean_holds μ ν r x hr hμ hν hcut
  rw [excess μ x hμ] at tm
  have hD : 0 < I - x * m := by
    have h := excess_pos μ x hμ hx
    rw [integral_sub (f := fun z : ℝ => z) (g := fun _ => x) hμ.integrableOn
      (integrableOn_const (measure_ne_top _ _)), setIntegral_const, smul_eq_mul, Measure.real] at h
    linarith
  have h1 : I / m * p ≤ p * (x + r * (I - x * m)) := hmean.trans tm
  have h2 : I / m ≤ x + r * (I - x * m) := by
    rw [mul_comm] at h1; exact le_of_mul_le_mul_left h1 hp
  have h3 : I - x * m ≤ r * (I - x * m) * m := by
    have := mul_le_mul_of_nonneg_right h2 hx.le
    rw [div_mul_cancel₀ _ hx.ne'] at this
    nlinarith
  nlinarith

theorem gaussianCutLifts_holds : GaussianCutLifts := by
  intro ν _ r x hr hν hp hmean hcut
  have hμ : Integrable id (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (ProbabilityTheory.memLp_id_gaussianReal 1)
  have hx : 0 < (ProbabilityTheory.gaussianReal 0 1 (Ioi x)).toReal := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    have := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h0
    simp at this
  exact cutLifts_holds _ ν r x hr hμ hν hx hp hmean hcut

theorem cutIsTight_holds : CutIsTight := by
  intro μ _ x hx
  have hfin : μ (Ioi x) ≠ ⊤ := measure_ne_top _ _
  refine ⟨fun θ => ?_, ?_⟩
  · rw [Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      inv_mul_cancel₀ hx.ne', one_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
  · rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, div_mul_cancel₀ _ hx.ne']

end LowerBounds.Reject.Lift
