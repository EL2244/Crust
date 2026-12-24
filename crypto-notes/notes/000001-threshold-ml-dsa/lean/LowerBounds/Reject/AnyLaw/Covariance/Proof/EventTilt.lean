import LowerBounds.Reject.Gauss.Proof.Laplace
/-! # Standard normal vectors: one direction split off, and exponentials of quadratic forms -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real
open LowerBounds.Reject.Gauss (phi phi_eq)
open scoped ENNReal NNReal RealInnerProductSpace

/-- A Gaussian integral in one variable. -/
theorem integral_exp_quadratic (l : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ t, exp (l * t - p * t ^ 2) ∂gaussianReal 0 1 = (√(1 + 2 * p))⁻¹ * exp (l ^ 2 / (2 * (1 + 2 * p))) := by
  have h1 : 0 < 1 + 2 * p := by positivity
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : ∀ w : ℝ, gaussianPDFReal 0 1 w • exp (l * w - p * w ^ 2) = (√(2 * π))⁻¹ * exp (l ^ 2 / (2 * (1 + 2 * p))) *
      exp (-(p + 1 / 2) * (w - l / (1 + 2 * p)) ^ 2) := fun w => by
    rw [smul_eq_mul, show gaussianPDFReal 0 1 w = phi w from rfl, phi_eq, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    congr 2; field_simp; ring
  simp_rw [this]
  rw [integral_const_mul, integral_sub_right_eq_self (fun w : ℝ => exp (-(p + 1 / 2) * w ^ 2)), integral_gaussian,
    mul_right_comm, ← sqrt_inv, ← sqrt_inv, ← sqrt_mul (by positivity)]
  congr 2
  have := pi_pos
  rw [show p + 1 / 2 = (1 + 2 * p) / 2 by ring]; field_simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- A linear form of a standard normal vector is its length times a standard normal. -/
theorem map_inner (l : E) :
    (stdGaussian E).map (fun x => ⟪l, x⟫) = (gaussianReal 0 1).map fun y => ‖l‖ * y := by
  have : IsProbabilityMeasure ((stdGaussian E).map fun x => ⟪l, x⟫) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  have : IsProbabilityMeasure ((gaussianReal 0 1).map fun y => ‖l‖ * y) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 := charFun_stdGaussian (t • l)
  have h2 := charFun_gaussianReal (μ := 0) (v := 1) (t * ‖l‖)
  rw [charFun_apply] at h1
  rw [charFun_apply_real] at h2
  rw [charFun_apply_real, charFun_apply_real, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  simp only [inner_smul_right, real_inner_comm l] at h1
  push_cast at h1 h2 ⊢
  simp only [← mul_assoc]
  rw [h2, h1]
  congr 1
  have e : ‖t • l‖ ^ 2 = (t * ‖l‖) ^ 2 := by rw [norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs]
  have e3 := congrArg (fun r : ℝ => (r : ℂ)) e
  push_cast at e3
  rw [e3]; ring

theorem integrable_exp_inner (l : E) : Integrable (fun x => exp ⟪l, x⟫) (stdGaussian E) := by
  have h : Integrable exp ((stdGaussian E).map fun x => ⟪l, x⟫) := by
    rw [map_inner, integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))]
    exact integrable_exp_mul_gaussianReal ‖l‖
  rwa [integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))] at h

/-- The part along a unit vector may be drawn afresh. -/
theorem map_split {e : E} (he : ‖e‖ = 1) :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (fun p => p.1 - ⟪e, p.1⟫ • e + p.2 • e) = stdGaussian E := by
  have : IsProbabilityMeasure
      (((stdGaussian E).prod (gaussianReal 0 1)).map fun p => p.1 - ⟪e, p.1⟫ • e + p.2 • e) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  have h1 := charFun_stdGaussian (ξ - ⟪e, ξ⟫ • e)
  have h2 := charFun_gaussianReal (μ := 0) (v := 1) ⟪e, ξ⟫
  rw [charFun_apply] at h1
  rw [charFun_apply_real] at h2
  rw [charFun_stdGaussian, charFun_apply, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  have e1 : ∀ p : E × ℝ, Complex.exp ((⟪p.1 - ⟪e, p.1⟫ • e + p.2 • e, ξ⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪p.1, ξ - ⟪e, ξ⟫ • e⟫ : ℝ) * Complex.I) * Complex.exp ((⟪e, ξ⟫ : ℝ) * p.2 * Complex.I) := fun p => by
    rw [← Complex.exp_add]
    congr 1
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e p.1]
    push_cast; ring
  simp_rw [e1]
  rw [integral_prod_mul (fun x : E => Complex.exp ((⟪x, ξ - ⟪e, ξ⟫ • e⟫ : ℝ) * Complex.I))
    (fun y : ℝ => Complex.exp ((⟪e, ξ⟫ : ℝ) * y * Complex.I)), h1, h2, ← Complex.exp_add]
  congr 1
  have e2 : ‖ξ - ⟪e, ξ⟫ • e‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪e, ξ⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, he, real_inner_smul_right, real_inner_comm e ξ, mul_one, norm_eq_abs, sq_abs]; ring
  have e3 := congrArg (fun r : ℝ => (r : ℂ)) e2
  push_cast at e3 ⊢
  rw [e3]; simp; ring

theorem integrable_exp_form (l : E) {q : E → ℝ} (hq : Measurable q) (h0 : ∀ x, 0 ≤ q x) :
    Integrable (fun x => exp (⟪l, x⟫ - q x)) (stdGaussian E) :=
  (integrable_exp_inner l).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => by
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_exp.2 (sub_le_self _ (h0 x)))

/-- A linear term raises the transform of a form that is not negative by at most `exp(‖l‖² / 2)`. -/
theorem tilt {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) (h0 : ∀ x, 0 ≤ ⟪x, S x⟫) (l : E) :
    ∫ x, exp (⟪l, x⟫ - ⟪x, S x⟫) ∂stdGaussian E ≤ exp (‖l‖ ^ 2 / 2) * ∫ x, exp (-⟪x, S x⟫) ∂stdGaussian E := by
  set b := hS.eigenvectorBasis rfl
  set p := hS.eigenvalues rfl
  have hc : Continuous S := S.continuous_of_finiteDimensional
  have hp : ∀ i, 0 ≤ p i := fun i => by
    have := h0 (b i)
    rw [hS.apply_eigenvectorBasis rfl i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at this
    simpa using this
  have key : ∀ m : E, ∫ x, exp (⟪m, x⟫ - ⟪x, S x⟫) ∂stdGaussian E =
      ∏ i, (√(1 + 2 * p i))⁻¹ * exp (⟪m, b i⟫ ^ 2 / (2 * (1 + 2 * p i))) := fun m => by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map (Measurable.aemeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop))]
    have e1 : ∀ x : Fin (Module.finrank ℝ E) → ℝ, exp (⟪m, ∑ i, x i • b i⟫ - ⟪∑ i, x i • b i, S (∑ i, x i • b i)⟫) =
        ∏ i, exp (⟪m, b i⟫ * x i - p i * x i ^ 2) := fun x => by
      have e2 : S (∑ i, x i • b i) = ∑ i, (x i * p i) • b i := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hS.apply_eigenvectorBasis rfl i, mul_smul]; rfl
      rw [e2, b.orthonormal.inner_sum x (fun i => x i * p i) Finset.univ, inner_sum, ← Finset.sum_sub_distrib, exp_sum]
      exact Finset.prod_congr rfl fun i _ => by
        rw [real_inner_smul_right]; congr 1; simp only [conj_trivial]; ring
    simp_rw [e1]
    rw [integral_fintype_prod_eq_prod (fun i (w : ℝ) => exp (⟪m, b i⟫ * w - p i * w ^ 2))]
    exact Finset.prod_congr rfl fun i _ => integral_exp_quadratic _ (hp i)
  have k0 := key 0
  simp only [inner_zero_left, zero_sub] at k0
  rw [key l, k0, ← b.sum_sq_inner_left l, Finset.sum_div, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have := hp i
  rw [mul_comm]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, exp_zero, mul_one]
  gcongr
  linarith

end LowerBounds.Reject.AnyLaw.Covariance
