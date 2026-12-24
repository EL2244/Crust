import Common.Tools.GaussTheta
/-! # Discrete and continuous Gaussians as measures

`D s μ` is the product of discrete Gaussians on `ι → ℤ`, `RR α` rounds a real vector at random by a discrete Gaussian of
width `α`, and `Gd μ s` and `N μ S` are the continuous distributions with their densities. -/
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss

/-- `ℝ^ι` with the Euclidean norm. -/
abbrev E (ι : Type) := EuclideanSpace ℝ ι

/-- The continuous Gaussian with mean `μ` and covariance matrix `S`. -/
noncomputable abbrev N {ι : Type} [Fintype ι] [DecidableEq ι] (μ : E ι) (S : Matrix ι ι ℝ) :
    Measure (E ι) := multivariateGaussian μ S

/-- The product `M x` as a continuous linear map. -/
noncomputable def mv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) : E ι →L[ℝ] E κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

@[simp] lemma mv_ofLp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : E ι) : (mv M x).ofLp = M *ᵥ x.ofLp := rfl

lemma mv_apply {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : E ι) (i : κ) : mv M x i = ∑ j, M i j * x j := rfl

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

lemma D_real_singleton (s μ : ι → ℝ) (z : ι → ℤ) :
    (D s μ).real {z} = ∏ i, dpm (s i) (μ i) (z i) := by
  rw [measureReal_def, D_singleton, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => dpm_nonneg _ _ _)]

/-- The mass of `D s μ` is in proportion to `exp(-∑ (z_i - μ_i)²/(2 s_i²))`. -/
theorem D_proportional (s μ : ι → ℝ) (z : ι → ℤ) :
    (D s μ).real {z} =
      rexp (-∑ i, ((z i : ℝ) - μ i) ^ 2 / (2 * s i ^ 2)) / ∏ i, theta (s i) (μ i) := by
  rw [D_real_singleton]
  unfold dpm rho
  rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  simp only [neg_div]

lemma measurable_theta (s : ℝ) : Measurable (theta s) := by
  unfold theta rho
  exact Measurable.tsum fun j => by fun_prop

lemma measurable_dpm (s : ℝ) (j : ℤ) : Measurable fun u => dpm s u j := by
  unfold dpm rho
  exact Measurable.div (by fun_prop) (measurable_theta s)

lemma measurable_D (s : ι → ℝ) : Measurable (D s) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp_rw [← Measure.tsum_indicator_apply_singleton _ t ht]
  refine Measurable.tsum fun z => ?_
  by_cases hz : z ∈ t
  · simp only [Set.indicator_of_mem hz, D_singleton]
    exact ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (measurable_pi_apply i))
  · simp only [Set.indicator_of_notMem hz]; exact measurable_const

/-- Randomised rounding: a discrete Gaussian of width `α` around the real point `u`. -/
noncomputable def RR (α : ℝ) : Kernel (E ι) (ι → ℤ) where
  toFun u := D (fun _ => α) u.ofLp
  measurable' := (measurable_D _).comp (by fun_prop)

lemma RR_apply (α : ℝ) (u : E ι) : RR α u = D (fun _ => α) u.ofLp := rfl

lemma isMarkovKernel_RR {α : ℝ} (hα : 0 < α) : IsMarkovKernel (RR (ι := ι) α) :=
  ⟨fun u => isProbabilityMeasure_D (fun _ => hα) u.ofLp⟩

lemma dpm_add_int (s u : ℝ) (v j : ℤ) : dpm s (u + v) j = dpm s u (j - v) := by
  unfold dpm
  rw [theta_add_int]
  push_cast
  congr 2; ring

/-- An integer shift of the centre shifts the distribution. -/
theorem D_add_int (s u : ι → ℝ) (v : ι → ℤ) :
    D s (fun i => u i + v i) = (D s u).map fun z => z + v := by
  refine Measure.ext_of_singleton fun z => ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  have : (fun y : ι → ℤ => y + v) ⁻¹' {z} = {z - v} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact eq_sub_iff_add_eq.symm
  rw [this, D_singleton, D_singleton]
  simp only [dpm_add_int, Pi.sub_apply]

/-- An integer vector as a point of `ℝ^ι`. -/
noncomputable def intE (v : ι → ℤ) : E ι := WithLp.toLp 2 fun i => (v i : ℝ)

/-- Randomised rounding commutes with integer shifts. -/
theorem RR_add_int (α : ℝ) (u : E ι) (v : ι → ℤ) :
    RR α (u + intE v) = (RR α u).map fun z => z + v :=
  D_add_int (fun _ => α) u.ofLp v

/-- The density of the continuous Gaussian of width `s`. -/
noncomputable def phi1 (s x : ℝ) : ℝ := rho s x / (s * √(2 * π))

/-- The product density of independent centred Gaussians. -/
noncomputable def phi (s : ι → ℝ) (x : ι → ℝ) : ℝ := ∏ i, phi1 (s i) (x i)

lemma phi1_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < phi1 s x :=
  div_pos (rho_pos _ _) (by positivity)

lemma phi_pos {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : ι → ℝ) : 0 < phi s x :=
  Finset.prod_pos fun i _ => phi1_pos (hs i) _

lemma continuous_phi1 (s : ℝ) : Continuous (phi1 s) := by
  unfold phi1 rho; fun_prop

lemma continuous_phi (s : ι → ℝ) : Continuous (phi s) := by
  unfold phi
  exact continuous_finsetProd _ fun i _ => (continuous_phi1 _).comp (continuous_apply i)

lemma phi1_le {s : ℝ} (hs : 0 < s) (x : ℝ) : phi1 s x ≤ 1 / (s * √(2 * π)) := by
  unfold phi1 rho
  gcongr
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by positivity)

lemma phi_le {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : ι → ℝ) :
    phi s x ≤ ∏ i, 1 / (s i * √(2 * π)) :=
  Finset.prod_le_prod₀ (fun i _ => (phi1_pos (hs i) _).le) fun i _ => phi1_le (hs i) _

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

lemma posSemidef_diag_sq (s : ι → ℝ) : (diagonal fun i => s i ^ 2).PosSemidef :=
  PosSemidef.diagonal fun i => sq_nonneg (s i)

/-- A diagonal covariance gives independent coordinates. -/
theorem N_diag_eq_map (μ : E ι) (s : ι → ℝ) :
    N μ (diagonal fun i => s i ^ 2) = (Gd μ.ofLp s).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun (E := E ι)
  ext t
  rw [charFun_multivariateGaussian (posSemidef_diag_sq s)]
  unfold Gd
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have h : ∀ i, ((sq0 (s i) : ℝ≥0) : ℝ) = s i ^ 2 := fun i => rfl
  simp only [h, PiLp.inner_apply, dotProduct, mulVec_diagonal, Finset.sum_sub_distrib]
  push_cast
  simp only [Finset.sum_mul, Finset.sum_div, RCLike.inner_apply, conj_trivial]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- `phi s (x - μ)` is the density of `N μ (diag s²)`. -/
theorem N_diag_eq_withDensity (μ : E ι) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    N μ (diagonal fun i => s i ^ 2) =
      volume.withDensity fun x : E ι => ENNReal.ofReal (phi s (x - μ).ofLp) := by
  rw [N_diag_eq_map, Gd_eq_withDensity _ hs]
  have hm : Measurable fun x : E ι => ENNReal.ofReal (phi s (x - μ).ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
  have hm' : Measurable fun x : ι → ℝ => ENNReal.ofReal (phi s (x - μ.ofLp)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hm hg,
    lintegral_withDensity_eq_lintegral_mul _ hm' (by fun_prop),
    ← (PiLp.volume_preserving_toLp ι).lintegral_comp (hm.mul hg)]
  rfl

end Common.Gauss
