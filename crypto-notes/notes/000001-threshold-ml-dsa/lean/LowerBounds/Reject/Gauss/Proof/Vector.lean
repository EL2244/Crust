import LowerBounds.Reject.Gauss.Statement
/-! # Vectors of independent Gaussians

A linear form in independent centred Gaussians is Gaussian; their joint density is the product of the densities; a
shift raises the density by at most the exponential of a linear form; and one entry of a product distribution can be
drawn afresh. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

theorem map_linear (v : ι → ℝ≥0) (a : ι → ℝ) :
    (Measure.pi fun i => gaussianReal 0 (v i)).map (fun u => ∑ i, a i * u i) =
      gaussianReal 0 (∑ i, a i ^ 2 * v i).toNNReal := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), charFun_gaussianReal]
  have : ∀ u : ι → ℝ, Complex.exp (t * ((∑ i, a i * u i : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp (((t * a i : ℝ) : ℂ) * (u i : ℂ) * Complex.I) := fun u => by
    rw [← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [this]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp (((t * a i : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => by positivity)]
  congr 1; push_cast
  simp only [mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pi_density (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i => gaussianReal 0 (v i)) =
      volume.withDensity fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (y i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ y : ι → ℝ, (univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (y i))) y =
      ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 (v i)) (y i)) := fun y => by
    by_cases hy : y ∈ univ.pi s
    · rw [indicator_of_mem hy]; congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hy i trivial) _).symm
    · rw [indicator_of_notMem hy]
      obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := by simpa using hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have h0 : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 (v i)) x := fun i x =>
    indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _
  simp_rw [h1]
  have hi : Integrable (fun y : ι → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 (v i)) (y i)) volume :=
    Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 (v i)).indicator (hs i)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => h0 i _),
    integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator (gaussianPDFReal 0 (v i))),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h0 i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [integral_indicator (hs i), gaussianReal_apply_eq_integral _ (hv i)]

theorem density_shift (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (z m : ι → ℝ) :
    ∏ i, gaussianPDFReal 0 (v i) ((z - m) i) ≤
      (∏ i, gaussianPDFReal 0 (v i) (z i)) * exp (∑ i, z i * m i / v i) := by
  rw [exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => gaussianPDFReal_nonneg _ _ _) fun i _ => ?_
  have hv' : (0 : ℝ) < v i := by exact_mod_cast pos_iff_ne_zero.2 (hv i)
  simp only [gaussianPDFReal, Pi.sub_apply, sub_zero, mul_assoc, ← exp_add]
  gcongr
  have : -z i ^ 2 / (2 * v i) + z i * m i / v i - -(z i - m i) ^ 2 / (2 * v i) = m i ^ 2 / (2 * v i) := by
    field_simp; ring
  have h2 : 0 ≤ m i ^ 2 / (2 * (v i : ℝ)) := by positivity
  linarith

/-- Replacing entry `j` of a draw from a product by a fresh draw from `ν` gives the product with `ν` at `j`. -/
theorem map_update [DecidableEq ι] {X : Type*} [MeasurableSpace X] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) (ν : Measure X) [IsProbabilityMeasure ν] :
    ((Measure.pi μ).prod ν).map (fun p => update p.1 j p.2) = Measure.pi (update μ j ν) := by
  have : ∀ i, IsProbabilityMeasure (update μ j ν i) := fun i => by
    by_cases h : i = j
    · subst h; rwa [update_self]
    · rw [update_of_ne h]; infer_instance
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have h : (fun p : (ι → X) × X => update p.1 j p.2) ⁻¹' univ.pi s = (univ.pi (update s j univ)) ×ˢ s j := by
    ext ⟨x, a⟩
    simp only [mem_preimage, mem_pi, mem_univ, true_imp_iff, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hi : i = j
      · subst hi; simp
      · simpa [update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h2
      · simpa [update_of_ne hi] using h1 i
  rw [h, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => update μ j ν i (s i)) (Finset.mem_univ j), update_self, update_self,
    measure_univ, one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [update_of_ne (Finset.ne_of_mem_erase hi), update_of_ne (Finset.ne_of_mem_erase hi)]

theorem lintegral_update [DecidableEq ι] {X : Type*} [MeasurableSpace X] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) (ν : Measure X) [IsProbabilityMeasure ν] {f : (ι → X) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi (update μ j ν) = ∫⁻ a, ∫⁻ x, f (update x j a) ∂Measure.pi μ ∂ν := by
  rw [← map_update μ j ν, lintegral_map hf measurable_update']
  exact lintegral_prod_symm _ (hf.comp measurable_update').aemeasurable

end LowerBounds.Reject.Gauss
