import LowerBounds.Reject.Gauss.Proof.Inverse
/-! # The challenge's quadratic form in a positive exponent

For a small positive multiple of the form `‖Cᵀ z‖²`, the mean of its exponential is at most the exponential of twice
the form's mean. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Matrix Gauss
open scoped ENNReal NNReal

variable {R n : ℕ}

theorem growth_one {a : ℝ} (ha : a < 1 / 2) :
    ∫ w, exp (a * w ^ 2) ∂gaussianReal 0 1 = (1 - 2 * a) ^ (-(1 / 2) : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : ∀ w : ℝ, gaussianPDFReal 0 1 w • exp (a * w ^ 2) = (√(2 * π))⁻¹ * exp (-(1 / 2 - a) * w ^ 2) := fun w => by
    rw [smul_eq_mul, show gaussianPDFReal 0 1 w = phi w from rfl, phi_eq, mul_assoc, ← exp_add]; congr 2; ring
  have h0 : 0 < 1 - 2 * a := by linarith
  have h1 : 0 < 1 / 2 - a := by linarith
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian, rpow_neg h0.le, ← sqrt_eq_rpow, ← sqrt_inv, ← sqrt_inv,
    ← sqrt_mul (by positivity)]
  congr 1; have := pi_pos
  rw [show 1 - 2 * a = 2 * (1 / 2 - a) by ring]; field_simp

theorem rpow_neg_half_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : (1 - x) ^ (-(1 / 2) : ℝ) ≤ exp x := by
  have h2 : 0 < 1 - x := by linarith
  rw [rpow_def_of_pos h2, exp_le_exp]
  have h3 := Real.one_sub_inv_le_log_of_pos h2
  have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀ h2]; nlinarith
  linarith

/-- The mean of `exp(s ‖Cᵀ z‖²)` for a standard normal `z`: positive, and at most `exp(2 s n τ)`. -/
theorem growth_std (C : Matrix (Fin n) (Fin n) ℝ) {τ s : ℝ} (hs : 0 ≤ s) (hsτ : 4 * s * τ ^ 2 ≤ 1)
    (h1 : ∑ a, ∑ b, C a b ^ 2 ≤ n * τ) (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) :
    0 < ∫ z, exp (s * seen C z) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
      ∫ z, exp (s * seen C z) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤ exp (2 * s * (n * τ)) := by
  have hA : (C * Cᵀ).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self C
  set b := hA.eigenvectorBasis
  set l := hA.eigenvalues
  have hsum : ∀ x : Fin n → ℝ, seen C (∑ i, x i • b i).ofLp = ∑ i, l i * x i ^ 2 := fun x => by
    have e1 : (C * Cᵀ) *ᵥ (∑ i, x i • b i).ofLp = (∑ i, (x i * l i) • b i).ofLp := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul, mul_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [hA.mulVec_eigenvectorBasis i]
    have e2 := b.orthonormal.inner_sum x (fun i => x i * l i) Finset.univ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at e2
    rw [seen_eq, e1, e2]
    exact Finset.sum_congr rfl fun i _ => by simp only [conj_trivial]; ring
  have hl : ∀ i, l i = seen C (b i).ofLp := fun i => by
    have := hsum (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ite_pow, one_pow, mul_ite, mul_one] at this
    rw [this]; simp
  have hl0 : ∀ i, 0 ≤ l i := fun i => hl i ▸ seen_nonneg _ _
  have hl1 : ∀ i, 2 * (s * l i) ≤ 1 / 2 := fun i => by
    have := h2 (b i).ofLp
    rw [← EuclideanSpace.real_norm_sq_eq, b.orthonormal.1 i, one_pow, mul_one, ← hl] at this
    nlinarith [mul_le_mul_of_nonneg_left this hs]
  have htr : ∑ i, l i ≤ n * τ := by
    have := hA.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this]
    simpa [trace, mul_apply, sq] using h1
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin n) => exp (s * seen C y.ofLp) := by
    unfold seen; fun_prop
  have step : ∫ z, exp (s * seen C z) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      ∫ x, exp (s * seen C (∑ i, x i • b i).ofLp) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    rw [← integral_map (φ := fun x : Fin n → ℝ => ∑ i, x i • b i) (Measurable.aemeasurable (by fun_prop))
      hm.aestronglyMeasurable, ← stdGaussian_eq_map_pi_orthonormalBasis b, ← map_pi_eq_stdGaussian,
      integral_map (Measurable.aemeasurable (by fun_prop)) hm.aestronglyMeasurable]
  rw [step]
  simp_rw [hsum, Finset.mul_sum, exp_sum, ← mul_assoc]
  rw [integral_fintype_prod_eq_prod (fun i (w : ℝ) => exp (s * l i * w ^ 2))]
  have e : ∀ i, ∫ w, exp (s * l i * w ^ 2) ∂gaussianReal 0 1 = (1 - 2 * (s * l i)) ^ (-(1 / 2) : ℝ) := fun i =>
    growth_one (by linarith [hl1 i])
  simp_rw [e]
  refine ⟨Finset.prod_pos fun i _ => rpow_pos_of_pos (by linarith [hl1 i]) _, ?_⟩
  refine (Finset.prod_le_prod₀ (fun i _ => rpow_nonneg (by linarith [hl1 i]) _) fun i _ =>
    rpow_neg_half_le (by have := hl0 i; positivity) (hl1 i)).trans ?_
  rw [← exp_sum, exp_le_exp, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left htr hs]

theorem growth_form (C : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (v : Fin R → ℝ≥0) {c : Fin R → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hcτ : ∀ r, 4 * (c r * v r) * τ ^ 2 ≤ 1) (h1 : ∑ a, ∑ b, C a b ^ 2 ≤ n * τ)
    (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) :
    ∫⁻ z, ENNReal.ofReal (exp (form C c z)) ∂(Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (v rk.1)) ≤
      ENNReal.ofReal (exp (∑ r, 2 * (c r * v r) * (n * τ))) := by
  have hb : ∀ r, 0 < ∫ z, exp (c r * seen C z) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (v r)) ∧
      ∫ z, exp (c r * seen C z) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (v r)) ≤
        exp (2 * (c r * v r) * (n * τ)) := fun r => by
    have hv : gaussianReal 0 (v r) = (gaussianReal 0 1).map (fun x => √(v r) * x) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp
    have hm : Measurable fun z : Fin n → ℝ => exp (c r * seen C z) := by unfold seen; fun_prop
    rw [hv, ← Measure.pi_map_pi (fun _ => Measurable.aemeasurable (by fun_prop)),
      integral_map (Measurable.aemeasurable (by fun_prop)) hm.aestronglyMeasurable]
    simp_rw [seen_smul, sq_sqrt (v r).coe_nonneg, ← mul_assoc]
    have := growth_std C (s := c r * v r) (mul_nonneg (hc r) (v r).coe_nonneg) (hcτ r) h1 h2
    simpa only [mul_assoc] using this
  have hc' := Measure.infinitePi_map_curry (fun (r : Fin R) (_ : Fin n) => gaussianReal 0 (v r))
  simp only [Measure.infinitePi_eq_pi] at hc'
  have e : ∫ z, exp (form C c z) ∂(Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (v rk.1)) =
      ∏ r, ∫ z, exp (c r * seen C z) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (v r)) := by
    rw [← integral_fintype_prod_eq_prod (fun r (y : Fin n → ℝ) => exp (c r * seen C y)), ← hc', integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [form, ← exp_sum]; rfl
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (e ▸ (Finset.prod_pos fun r _ => (hb r).1).ne'))
    (ae_of_all _ fun z => (exp_pos _).le), e, exp_sum]
  exact ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun r _ => (hb r).1.le) fun r _ => (hb r).2)

end LowerBounds.Reject.Discrete
