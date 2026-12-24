import Ml87.Glaze.Common.Tools.GaussTheta
-- A copy of `Common.Tools.GaussMeasure`, cut to what is used here, with no constant changed.
/-! # Discrete and continuous Gaussians as measures -/
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The mass `ρ_s(j - u)/θ_s(u)` of the discrete Gaussian at `j`. -/
noncomputable def dpm (s u : ℝ) (j : ℤ) : ℝ := rho s ((j : ℝ) - u) / theta s u

/-- The discrete Gaussian on `ℤ` as a measure. -/
noncomputable def D1 (s u : ℝ) : Measure ℤ :=
  Measure.count.withDensity fun j => ENNReal.ofReal (dpm s u j)

instance (s u : ℝ) : SigmaFinite (D1 s u) := by unfold D1; infer_instance

lemma theta_nonneg (s u : ℝ) : 0 ≤ theta s u := tsum_nonneg fun _ => (rho_pos _ _).le

lemma dpm_nonneg (s u : ℝ) (j : ℤ) : 0 ≤ dpm s u j :=
  div_nonneg (rho_pos _ _).le (theta_nonneg _ _)

lemma D1_singleton (s u : ℝ) (j : ℤ) : D1 s u {j} = ENNReal.ofReal (dpm s u j) := by
  unfold D1
  rw [withDensity_apply _ (measurableSet_singleton j), lintegral_singleton]
  simp

lemma isProbabilityMeasure_D1 {s : ℝ} (hs : 0 < s) (u : ℝ) : IsProbabilityMeasure (D1 s u) := by
  constructor
  unfold D1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (dpm_nonneg s u) ((summable_rho hs u).div_const _)]
  unfold dpm
  rw [tsum_div_const]
  change ENNReal.ofReal (theta s u / theta s u) = 1
  rw [div_self (theta_pos hs u).ne', ENNReal.ofReal_one]

/-- Independent discrete Gaussians, with a width and a centre for each coordinate. -/
noncomputable def D (s : ι → ℝ) (μ : ι → ℝ) : Measure (ι → ℤ) := Measure.pi fun i => D1 (s i) (μ i)

lemma isProbabilityMeasure_D {s : ι → ℝ} (hs : ∀ i, 0 < s i) (μ : ι → ℝ) :
    IsProbabilityMeasure (D s μ) := by
  have := fun i => isProbabilityMeasure_D1 (hs i) (μ i)
  unfold D; infer_instance

lemma D_singleton (s μ : ι → ℝ) (z : ι → ℤ) :
    D s μ {z} = ENNReal.ofReal (∏ i, dpm (s i) (μ i) (z i)) := by
  unfold D
  rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _]
  simp only [D1_singleton]

lemma measurable_theta (s : ℝ) : Measurable (theta s) := by
  unfold theta rho
  exact Measurable.tsum fun j => by fun_prop

lemma measurable_dpm (s : ℝ) (j : ℤ) : Measurable fun u => dpm s u j := by
  unfold dpm rho
  exact Measurable.div (by fun_prop) (measurable_theta s)

/-- The density of the continuous Gaussian of width `s`. -/
noncomputable def phi1 (s x : ℝ) : ℝ := rho s x / (s * √(2 * π))

/-- The product density of independent centred Gaussians. -/
noncomputable def phi (s : ι → ℝ) (x : ι → ℝ) : ℝ := ∏ i, phi1 (s i) (x i)

lemma phi1_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < phi1 s x :=
  div_pos (rho_pos _ _) (by positivity)

lemma continuous_phi1 (s : ℝ) : Continuous (phi1 s) := by
  unfold phi1 rho; fun_prop

lemma continuous_phi (s : ι → ℝ) : Continuous (phi s) := by
  unfold phi
  exact continuous_finsetProd _ fun i _ => (continuous_phi1 _).comp (continuous_apply i)

/-- The variance `s²` as a nonnegative real. -/
noncomputable def sq0 (s : ℝ) : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩

lemma sq0_ne {s : ℝ} (hs : 0 < s) : sq0 s ≠ 0 := by
  intro h
  have : ((sq0 s : ℝ≥0) : ℝ) = 0 := by rw [h]; rfl
  have h2 : s ^ 2 = 0 := this
  exact (pow_pos hs 2).ne' h2

lemma gaussianPDFReal_eq_phi1 {s : ℝ} (hs : 0 < s) (μ x : ℝ) :
    gaussianPDFReal μ (sq0 s) x = phi1 s (x - μ) := by
  unfold gaussianPDFReal phi1 rho
  have : ((sq0 s : ℝ≥0) : ℝ) = s ^ 2 := rfl
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  field_simp

/-- A product of measures with integrable densities has the product density. -/
lemma pi_withDensity_ofReal {X : Type} [MeasurableSpace X] (ν : ι → Measure X)
    [∀ i, SigmaFinite (ν i)] (f : ι → X → ℝ) (hf0 : ∀ i x, 0 ≤ f i x)
    (hf : ∀ i, Integrable (f i) (ν i)) :
    (Measure.pi fun i => (ν i).withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi ν).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := f) fun i => (hf i).restrict)
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hf0 i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      fun i _ => integral_nonneg fun x => hf0 i x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (ht i), ofReal_integral_eq_lintegral_ofReal (hf i).restrict
    (Filter.Eventually.of_forall fun x => hf0 i x)]

/-- Independent continuous Gaussians on plain vectors. -/
noncomputable def Gd (μ s : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal (μ i) (sq0 (s i))

instance (μ s : ι → ℝ) : IsProbabilityMeasure (Gd μ s) := by unfold Gd; infer_instance

lemma Gd_eq_withDensity (μ : ι → ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    Gd μ s = volume.withDensity fun x => ENNReal.ofReal (phi s (x - μ)) := by
  unfold Gd
  have h : ∀ i, gaussianReal (μ i) (sq0 (s i)) =
      volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal (μ i) (sq0 (s i)) x) :=
    fun i => gaussianReal_of_var_ne_zero _ (sq0_ne (hs i))
  simp_rw [h]
  rw [pi_withDensity_ofReal (fun _ => volume) (fun i x => gaussianPDFReal (μ i) (sq0 (s i)) x)
    (fun i x => gaussianPDFReal_nonneg _ _ _) fun i => integrable_gaussianPDFReal _ _]
  simp_rw [gaussianPDFReal_eq_phi1 (hs _)]
  rfl

end Common.Gauss
