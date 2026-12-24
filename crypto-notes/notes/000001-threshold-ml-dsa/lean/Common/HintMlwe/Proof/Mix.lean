import Common.Tools.GaussHintLaw
/-! # Mixing two continuous Gaussians

A draw around `C h` with covariance `s0 (I - C Cᵀ/B)`, for `h` Gaussian around `s` with variance `s0/B`, is a draw around
`C s` with covariance `s0 I`, as the characteristic functions show. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Complex
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

set_option linter.unusedSectionVars false

namespace Common.Gauss

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A multivariate Gaussian is an image of the standard one. -/
theorem lintegral_N (μ : E ι) (S : Matrix ι ι ℝ) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂N μ S = ∫⁻ x, F (μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) ∂stdGaussian (E ι) := by
  unfold N multivariateGaussian
  rw [lintegral_map hF (by fun_prop)]

/-- The inner product of `C y` with `t` is that of `y` with `Cᵀ t`. -/
lemma inner_mulVec (C : Matrix ι κ ℝ) (y : κ → ℝ) (t : E ι) :
    ⟪(WithLp.toLp 2 (C *ᵥ y) : E ι), t⟫_ℝ = ⟪(WithLp.toLp 2 y : E κ), WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct, transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The characteristic function of the image of independent centred Gaussians. -/
lemma integral_exp_inner_Gd (C : Matrix ι κ ℝ) {sg : ℝ} (t : E ι) :
    ∫ y, cexp (⟪(WithLp.toLp 2 (C *ᵥ y) : E ι), t⟫_ℝ * I) ∂Gd 0 (fun _ : κ => sg) =
      cexp (((-((sq0 sg : ℝ) * ∑ k, (Cᵀ *ᵥ t.ofLp) k ^ 2 / 2) : ℝ) : ℂ)) := by
  have h1 : ∀ y : κ → ℝ, ⟪(WithLp.toLp 2 (C *ᵥ y) : E ι), t⟫_ℝ =
      ⟪(WithLp.toLp 2 y : E κ), WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)⟫_ℝ := fun y => inner_mulVec C y t
  simp_rw [h1]
  have h2 := charFun_pi (E := fun _ : κ => ℝ) (μ := fun _ => gaussianReal 0 (sq0 sg))
    (WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp))
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)] at h2
  change ∫ y, _ ∂Measure.pi (fun _ => gaussianReal 0 (sq0 sg)) = _
  rw [h2]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The quadratic form of `s0 (I - C Cᵀ/B)`. -/
lemma quad_cov (C : Matrix ι κ ℝ) (s0 B : ℝ) (t : ι → ℝ) :
    t ⬝ᵥ (s0 • (1 - B⁻¹ • (C * Cᵀ))) *ᵥ t = s0 * (t ⬝ᵥ t - B⁻¹ * ((Cᵀ *ᵥ t) ⬝ᵥ (Cᵀ *ᵥ t))) := by
  have h : t ⬝ᵥ (C * Cᵀ) *ᵥ t = (Cᵀ *ᵥ t) ⬝ᵥ (Cᵀ *ᵥ t) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul, dotProduct_sub, h, smul_eq_mul]

/-- Mixing. -/
theorem mix (C : Matrix ι κ ℝ) (s : κ → ℝ) {sg s0 B : ℝ} (hsg2 : sg ^ 2 = s0 / B)
    (hS : (s0 • (1 - B⁻¹ • (C * Cᵀ))).PosSemidef) (h0 : 0 ≤ s0) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, (∫⁻ u, F u ∂N (WithLp.toLp 2 (C *ᵥ (s + y))) (s0 • (1 - B⁻¹ • (C * Cᵀ)))) ∂Gd 0 (fun _ : κ => sg) =
      ∫⁻ u, F u ∂N (WithLp.toLp 2 (C *ᵥ s)) (diagonal fun _ => s0) := by
  set S := s0 • (1 - B⁻¹ • (C * Cᵀ)) with hSdef
  set L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let Φ : (κ → ℝ) × E ι → E ι := fun p => WithLp.toLp 2 (C *ᵥ (s + p.1)) + L p.2
  have hΦ : Continuous Φ := by
    refine Continuous.add ?_ (L.continuous.comp continuous_snd)
    refine (PiLp.continuous_toLp 2 _).comp ?_
    exact (Continuous.matrix_mulVec continuous_const (continuous_const.add continuous_fst))
  have hlaw : ((Gd 0 (fun _ : κ => sg)).prod (stdGaussian (E ι))).map Φ =
      N (WithLp.toLp 2 (C *ᵥ s)) (diagonal fun _ => s0) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map hΦ.measurable.aemeasurable (by fun_prop)]
    have hsplit : ∀ p : (κ → ℝ) × E ι, cexp (⟪Φ p, t⟫_ℝ * I) =
        cexp (⟪(WithLp.toLp 2 (C *ᵥ s) : E ι), t⟫_ℝ * I) *
          (cexp (⟪(WithLp.toLp 2 (C *ᵥ p.1) : E ι), t⟫_ℝ * I) * cexp (⟪L p.2, t⟫_ℝ * I)) := by
      intro p
      simp only [Φ, mulVec_add, WithLp.toLp_add, inner_add_left]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hsplit]
    rw [integral_const_mul, integral_prod_mul (fun y : κ → ℝ => cexp (⟪(WithLp.toLp 2 (C *ᵥ y) : E ι), t⟫_ℝ * I))
      (fun x : E ι => cexp (⟪L x, t⟫_ℝ * I)), integral_exp_inner_Gd]
    have hstd : ∫ x, cexp (⟪L x, t⟫_ℝ * I) ∂stdGaussian (E ι) = charFun (N 0 S) t := by
      unfold N multivariateGaussian
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      simp only [zero_add]
      rfl
    rw [hstd, charFun_multivariateGaussian hS, charFun_multivariateGaussian (PosSemidef.diagonal fun _ => h0),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hq := quad_cov C s0 B t.ofLp
    have hsq : ((sq0 sg : ℝ≥0) : ℝ) = s0 / B := by
      change sg ^ 2 = s0 / B
      exact hsg2
    have hd : t.ofLp ⬝ᵥ (diagonal fun _ => s0) *ᵥ t.ofLp = s0 * (t.ofLp ⬝ᵥ t.ofLp) := by
      simp only [mulVec_diagonal, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hc : ∑ k, (Cᵀ *ᵥ t.ofLp) k ^ 2 / 2 = (Cᵀ *ᵥ t.ofLp) ⬝ᵥ (Cᵀ *ᵥ t.ofLp) / 2 := by
      rw [← Finset.sum_div]
      simp only [dotProduct, sq]
    rw [real_inner_comm t, inner_zero_right, hSdef, hq, hd, hc, hsq]
    push_cast
    ring
  calc _ = ∫⁻ y, ∫⁻ x, F (Φ (y, x)) ∂stdGaussian (E ι) ∂Gd 0 (fun _ : κ => sg) := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_N _ _ hF]
    _ = ∫⁻ p, F (Φ p) ∂((Gd 0 (fun _ : κ => sg)).prod (stdGaussian (E ι))) :=
        (lintegral_prod _ (hF.comp hΦ.measurable).aemeasurable).symm
    _ = ∫⁻ u, F u ∂(((Gd 0 (fun _ : κ => sg)).prod (stdGaussian (E ι))).map Φ) :=
        (lintegral_map hF hΦ.measurable).symm
    _ = _ := by rw [hlaw]

end Common.Gauss
