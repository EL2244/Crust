import LowerBounds.Reject.Masked.Statement
/-! # A function of mean zero has a small mean against a density that is nearly constant -/
noncomputable section
namespace LowerBounds.Reject.Masked.ErrorLate
open MeasureTheory ProbabilityTheory Real Function
open scoped ENNReal NNReal

/-- The inequality of Cauchy and Schwarz. -/
theorem schwarz {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg

theorem half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

/-- The mean is the nearest constant. -/
theorem mean_nearest {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {Ψ : Y → ℝ}
    (hΨ : Measurable Ψ) (c : ℝ) (hE : ∫⁻ y, ‖Ψ y - c‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∫⁻ y, ‖Ψ y - ∫ y, Ψ y ∂μ‖ₑ ^ 2 ∂μ ≤ ∫⁻ y, ‖Ψ y - c‖ₑ ^ 2 ∂μ := by
  have h2 : MemLp (fun y => Ψ y - c) 2 μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hΨ.sub_const c).aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hE.lt_top
  have h3 : MemLp Ψ 2 μ := (h2.add (memLp_const c)).ae_eq (ae_of_all _ fun y => sub_add_cancel _ _)
  have e : ∀ {g : Y → ℝ}, MemLp g 2 μ → ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ y, g y ^ 2 ∂μ) := fun hg => by
    rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun y => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [e h2, e (g := fun y => Ψ y - ∫ y, Ψ y ∂μ) (h3.sub (memLp_const _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := variance_le_expectation_sq (μ := μ) h2.aestronglyMeasurable
  rw [variance_sub_const hΨ.aestronglyMeasurable, variance_eq_integral hΨ.aemeasurable] at h4
  exact h4

/-- On one probability space. -/
theorem one {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {Ψ φ : Y → ℝ} (hΨ : Measurable Ψ)
    (hφ : Measurable φ) (hi : Integrable φ μ) (h0 : ∫ y, φ y ∂μ = 0) (c : ℝ) (hE : ∫⁻ y, ‖Ψ y - c‖ₑ ^ 2 ∂μ ≠ ∞) :
    ‖∫ y, Ψ y ^ 2 * φ y ∂μ‖ₑ ≤ (∫⁻ y, ‖Ψ y - c‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
      ((∫⁻ y, ‖Ψ y‖ₑ ^ 2 * ‖φ y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) +
        ((∫⁻ y, ‖Ψ y‖ₑ ^ 2 ∂μ) * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) := by
  by_cases hI : Integrable (fun y => Ψ y ^ 2 * φ y) μ
  swap
  · rw [integral_undef hI]; simp
  set m := ∫ y, Ψ y ∂μ with hm
  have e : ∫ y, Ψ y ^ 2 * φ y ∂μ = ∫ y, (Ψ y - m) * (Ψ y * φ y + m * φ y) ∂μ := by
    have : ∀ y, (Ψ y - m) * (Ψ y * φ y + m * φ y) = Ψ y ^ 2 * φ y - m ^ 2 * φ y := fun y => by ring
    simp_rw [this]
    rw [integral_sub hI (hi.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]
  have hm2 : ‖m‖ₑ ^ 2 ≤ ∫⁻ y, ‖Ψ y‖ₑ ^ 2 ∂μ := by
    have h := (enorm_integral_le_lintegral_enorm (μ := μ) Ψ).trans
      (by simpa using schwarz μ (g := fun _ => 1) hΨ.enorm.aemeasurable aemeasurable_const :
        ∫⁻ y, ‖Ψ y‖ₑ ∂μ ≤ (∫⁻ y, ‖Ψ y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    exact (pow_le_pow_left' h 2).trans_eq (half_sq _)
  have mΨ : Measurable fun y => ‖Ψ y - m‖ₑ := (hΨ.sub_const m).enorm
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ y, ‖(Ψ y - m) * (Ψ y * φ y + m * φ y)‖ₑ ∂μ
      ≤ ∫⁻ y, ‖Ψ y - m‖ₑ * (‖Ψ y‖ₑ * ‖φ y‖ₑ) + ‖Ψ y - m‖ₑ * (‖m‖ₑ * ‖φ y‖ₑ) ∂μ := lintegral_mono fun y => by
        rw [enorm_mul, ← mul_add, ← enorm_mul (Ψ y), ← enorm_mul m]
        exact mul_le_mul_right (enorm_add_le _ _) _
    _ = _ + _ := lintegral_add_left (mΨ.mul (hΨ.enorm.mul hφ.enorm)) _
    _ ≤ _ := add_le_add (schwarz μ mΨ.aemeasurable (hΨ.enorm.mul hφ.enorm).aemeasurable)
        (schwarz μ mΨ.aemeasurable (hφ.enorm.const_mul _).aemeasurable)
    _ ≤ _ := by
        rw [← mul_add]
        refine mul_le_mul' (ENNReal.rpow_le_rpow (mean_nearest μ hΨ c hE) (by norm_num)) (add_le_add ?_ ?_)
        · exact le_of_eq (by congr 1; exact lintegral_congr fun y => mul_pow ‖Ψ y‖ₑ ‖φ y‖ₑ 2)
        · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          simp only [mul_pow]
          rw [lintegral_const_mul _ (hφ.enorm.pow_const 2)]
          exact mul_le_mul_left hm2 _

/-- Over a space `Ω` with a resampling map `τ` that keeps its measure. The function `S` does not see the resampling, and `φ`
has mean zero under it. -/
theorem global {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (ν : Measure Ω) [SFinite ν] (μ : Measure Y)
    [IsProbabilityMeasure μ] {τ : Ω × Y → Ω} (hτ : MeasurePreserving τ (ν.prod μ) ν)
    (hτ2 : ∀ ω y y', τ (τ (ω, y), y') = τ (ω, y')) {Ψ S φ : Ω → ℝ} (hΨ : Measurable Ψ) (hS : Measurable S)
    (hφ : Measurable φ) (hSτ : ∀ ω y, S (τ (ω, y)) = S ω)
    (h0 : ∀ ω, Integrable (fun y => φ (τ (ω, y))) μ ∧ ∫ y, φ (τ (ω, y)) ∂μ = 0) (hE : ∫⁻ ω, ‖Ψ ω - S ω‖ₑ ^ 2 ∂ν ≠ ∞) :
    ‖∫ ω, Ψ ω ^ 2 * φ ω ∂ν‖ₑ ≤ (∫⁻ ω, ‖Ψ ω - S ω‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
      ((∫⁻ ω, ‖Ψ ω‖ₑ ^ 2 * ‖φ ω‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) +
        (∫⁻ ω, ∫⁻ y, ‖Ψ (τ (ω, y))‖ₑ ^ 2 * ‖φ ω‖ₑ ^ 2 ∂μ ∂ν) ^ (1 / 2 : ℝ)) := by
  by_cases hI : Integrable (fun ω => Ψ ω ^ 2 * φ ω) ν
  swap
  · rw [integral_undef hI]; simp
  have mτ := hτ.measurable
  have via : ∀ {k : Ω → ℝ≥0∞}, Measurable k → ∫⁻ ω, ∫⁻ y, k (τ (ω, y)) ∂μ ∂ν = ∫⁻ ω, k ω ∂ν := fun hk => by
    rw [← hτ.lintegral_comp hk]; exact (lintegral_prod _ (hk.comp mτ).aemeasurable).symm
  have mvia : ∀ {k : Ω → ℝ≥0∞}, Measurable k → Measurable fun ω => ∫⁻ y, k (τ (ω, y)) ∂μ := fun hk =>
    (hk.comp mτ).lintegral_prod_right'
  have m1 : Measurable fun ω => ‖Ψ ω - S ω‖ₑ ^ 2 := (hΨ.sub hS).enorm.pow_const 2
  have m2 : Measurable fun ω => ‖Ψ ω‖ₑ ^ 2 := hΨ.enorm.pow_const 2
  have m3 : Measurable fun ω => ‖φ ω‖ₑ ^ 2 := hφ.enorm.pow_const 2
  have hfin : ∀ᵐ ω ∂ν, ∫⁻ y, ‖Ψ (τ (ω, y)) - S (τ (ω, y))‖ₑ ^ 2 ∂μ < ∞ :=
    ae_lt_top (mvia m1) (by rwa [via m1])
  have hI' : Integrable (fun p => Ψ (τ p) ^ 2 * φ (τ p)) (ν.prod μ) := (hτ.integrable_comp hI.1).2 hI
  have e : ∫ ω, Ψ ω ^ 2 * φ ω ∂ν = ∫ ω, ∫ y, Ψ (τ (ω, y)) ^ 2 * φ (τ (ω, y)) ∂μ ∂ν := by
    rw [← integral_prod _ hI', ← hτ.map_eq, integral_map mτ.aemeasurable (hτ.map_eq.symm ▸ hI.1), hτ.map_eq]
  have e3 : ∫⁻ ω, (∫⁻ y, ‖Ψ (τ (ω, y))‖ₑ ^ 2 ∂μ) * ∫⁻ y, ‖φ (τ (ω, y))‖ₑ ^ 2 ∂μ ∂ν =
      ∫⁻ ω, ∫⁻ y, ‖Ψ (τ (ω, y))‖ₑ ^ 2 * ‖φ ω‖ₑ ^ 2 ∂μ ∂ν := by
    have : ∀ ω, ∫⁻ y, ‖Ψ (τ (ω, y))‖ₑ ^ 2 * ‖φ ω‖ₑ ^ 2 ∂μ = (∫⁻ y, ‖Ψ (τ (ω, y))‖ₑ ^ 2 ∂μ) * ‖φ ω‖ₑ ^ 2 := fun ω =>
      lintegral_mul_const _ (m2.comp (mτ.comp measurable_prodMk_left))
    simp_rw [this]
    rw [← via (k := fun ω => (∫⁻ y, ‖Ψ (τ (ω, y))‖ₑ ^ 2 ∂μ) * ‖φ ω‖ₑ ^ 2) ((mvia m2).mul m3)]
    refine lintegral_congr fun ω => ?_
    simp only [hτ2]
    exact (lintegral_const_mul _ (m3.comp (mτ.comp measurable_prodMk_left))).symm
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae (hfin.mono fun ω hω =>
    one μ (hΨ.comp (mτ.comp measurable_prodMk_left)) (hφ.comp (mτ.comp measurable_prodMk_left)) (h0 ω).1 (h0 ω).2 (S ω)
      (by simpa only [hSτ, comp_apply] using hω.ne))).trans ?_)
  have a1 := ((mvia m1).pow_const (1 / 2 : ℝ))
  have m4 : Measurable fun ω => ‖Ψ ω‖ₑ ^ 2 * ‖φ ω‖ₑ ^ 2 := m2.mul m3
  have a2 := ((mvia m4).pow_const (1 / 2 : ℝ))
  have a3 : Measurable fun ω => ((∫⁻ y, ‖Ψ (τ (ω, y))‖ₑ ^ 2 ∂μ) * ∫⁻ y, ‖φ (τ (ω, y))‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
    ((mvia m2).mul (mvia m3)).pow_const _
  simp only [hSτ] at a1
  simp only [comp_apply, mul_add]
  refine (lintegral_add_left (a1.mul a2) _).trans_le ?_
  refine add_le_add ((schwarz ν a1.aemeasurable a2.aemeasurable).trans_eq ?_)
    ((schwarz ν a1.aemeasurable a3.aemeasurable).trans_eq ?_)
  · simp only [half_sq]
    rw [via m4, ← via m1]; simp only [hSτ]
  · simp only [half_sq]
    rw [e3, ← via m1]; simp only [hSτ]

/-- Two weighted spaces give two functions the same mean if they give all functions of them the same mean. -/
theorem transfer {X X' : Type} [MeasurableSpace X] [MeasurableSpace X'] (μ : Measure X) (μ' : Measure X') {u f : X → ℝ}
    {u' f' : X' → ℝ} (hu : Measurable u) (hu' : Measurable u') (hf : Measurable f) (hf' : Measurable f')
    (h0 : ∀ x, 0 ≤ u x) (h0' : ∀ x, 0 ≤ u' x) (h : ∀ k : ℝ → ℝ≥0∞, Measurable k →
      ∫⁻ x, ENNReal.ofReal (u x) * k (f x) ∂μ = ∫⁻ x, ENNReal.ofReal (u' x) * k (f' x) ∂μ') :
    ∫ x, u x * f x ∂μ = ∫ x, u' x * f' x ∂μ' := by
  have key : ∀ {Z : Type} [MeasurableSpace Z] (ν : Measure Z) {v g : Z → ℝ}, Measurable v → Measurable g →
      (∀ x, 0 ≤ v x) → ∫ x, v x * g x ∂ν = ∫ t, t ∂(ν.withDensity fun x => ENNReal.ofReal (v x)).map g := by
    intro Z _ ν v g hv hg hv0
    rw [integral_map (f := fun t => t) hg.aemeasurable aestronglyMeasurable_id,
      integral_withDensity_eq_integral_toReal_smul hv.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [ENNReal.toReal_ofReal (hv0 x)])
  rw [key μ hu hf h0, key μ' hu' hf' h0']
  congr 1
  refine Measure.ext_of_lintegral _ fun k hk => ?_
  rw [lintegral_map hk hf, lintegral_map hk hf']
  exact (lintegral_withDensity_eq_lintegral_mul _ hu.ennreal_ofReal (hk.comp hf)).trans ((h k hk).trans
    (lintegral_withDensity_eq_lintegral_mul _ hu'.ennreal_ofReal (hk.comp hf')).symm)

end LowerBounds.Reject.Masked.ErrorLate
