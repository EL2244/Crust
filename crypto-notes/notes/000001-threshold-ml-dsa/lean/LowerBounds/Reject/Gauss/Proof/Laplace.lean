import LowerBounds.Reject.Gauss.Proof.Tail
/-! # The Laplace transform of a challenge's quadratic form

For a standard normal vector `z`, the form `‖Cᵀ z‖²` is a sum of squares of independent normals weighed by the
eigenvalues of `C Cᵀ`. These lie in `[0, τ²]` and sum to at least `n τ`, so the form's Laplace transform is at most
that of `τ²` times a chi-square with `n / τ` degrees of freedom. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The squared length of `Cᵀ z`. -/
def seen (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ := ∑ b, (∑ a, C a b * z a) ^ 2

theorem seen_nonneg (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : 0 ≤ seen C z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_seen (C : Matrix (Fin n) (Fin n) ℝ) : Measurable (seen C) := by unfold seen; fun_prop

theorem seen_smul (C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (z : Fin n → ℝ) :
    seen C (fun a => c * z a) = c ^ 2 * seen C z := by
  simp only [seen, Finset.mul_sum, ← mul_pow]
  exact Finset.sum_congr rfl fun b _ => by congr 1; exact Finset.sum_congr rfl fun a _ => by ring

theorem seen_eq (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : seen C z = z ⬝ᵥ ((C * Cᵀ) *ᵥ z) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [seen, dotProduct, mulVec, transpose_apply, sq]

theorem laplace_one' {a : ℝ} (ha : 0 < 1 + 2 * a) :
    ∫ w, exp (-(a * w ^ 2)) ∂gaussianReal 0 1 = (1 + 2 * a) ^ (-(1 / 2) : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : ∀ w : ℝ, gaussianPDFReal 0 1 w • exp (-(a * w ^ 2)) = (√(2 * π))⁻¹ * exp (-(a + 1 / 2) * w ^ 2) := fun w => by
    rw [smul_eq_mul, show gaussianPDFReal 0 1 w = phi w from rfl, phi_eq, mul_assoc, ← exp_add]; congr 2; ring
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian, rpow_neg ha.le, ← sqrt_eq_rpow, ← sqrt_inv, ← sqrt_inv,
    ← sqrt_mul (by positivity)]
  congr 1
  have := pi_pos
  rw [show a + 1 / 2 = (1 + 2 * a) / 2 by ring]; field_simp

theorem laplace_one {a : ℝ} (ha : 0 ≤ a) :
    ∫ w, exp (-(a * w ^ 2)) ∂gaussianReal 0 1 = (1 + 2 * a) ^ (-(1 / 2) : ℝ) := laplace_one' (by positivity)

/-- The transform at either sign of `s`. -/
theorem laplace_general (C : Matrix (Fin n) (Fin n) ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < 1 + 2 * s * τ ^ 2)
    (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) :
    ∫ z, exp (-(s * seen C z)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≠ 0 ∧
    ∫ z, exp (-(s * seen C z)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      (1 + 2 * s * τ ^ 2) ^ (-((∑ a, ∑ b, C a b ^ 2) / (2 * τ ^ 2)) : ℝ) := by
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
  have hl1 : ∀ i, l i ≤ τ ^ 2 := fun i => by
    have := h2 (b i).ofLp
    rwa [← EuclideanSpace.real_norm_sq_eq, b.orthonormal.1 i, one_pow, mul_one, ← hl] at this
  have htr : ∑ a, ∑ b, C a b ^ 2 = ∑ i, l i := by
    have := hA.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this]
    simp [trace, mul_apply, sq]
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin n) => exp (-(s * seen C y.ofLp)) := by
    unfold seen; fun_prop
  have step : ∫ z, exp (-(s * seen C z)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      ∫ x, exp (-(s * seen C (∑ i, x i • b i).ofLp)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    rw [← integral_map (φ := fun x : Fin n → ℝ => ∑ i, x i • b i) (Measurable.aemeasurable (by fun_prop))
      hm.aestronglyMeasurable, ← stdGaussian_eq_map_pi_orthonormalBasis b, ← map_pi_eq_stdGaussian,
      integral_map (Measurable.aemeasurable (by fun_prop)) hm.aestronglyMeasurable]
  rw [step]
  simp_rw [hsum, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum, ← mul_assoc]
  rw [integral_fintype_prod_eq_prod (fun i (w : ℝ) => exp (-(s * l i * w ^ 2)))]
  have hp : ∀ i, 0 < 1 + 2 * (s * l i) := fun i => by
    rcases le_total 0 s with h | h
    · have := hl0 i; positivity
    · nlinarith [mul_le_mul_of_nonneg_left (hl1 i) (neg_nonneg.2 h)]
  simp_rw [fun i => laplace_one' (hp i)]
  refine ⟨(Finset.prod_pos fun i _ => rpow_pos_of_pos (hp i) _).ne', ?_⟩
  calc ∏ i, (1 + 2 * (s * l i)) ^ (-(1 / 2) : ℝ) ≤ ∏ i, (1 + 2 * s * τ ^ 2) ^ (-(l i / (2 * τ ^ 2))) := by
        refine Finset.prod_le_prod₀ (fun i _ => rpow_nonneg (hp i).le _) fun i _ => ?_
        have h0 := hl0 i
        rw [show -(l i / (2 * τ ^ 2)) = l i / τ ^ 2 * -(1 / 2) by field_simp, rpow_mul hs.le]
        refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        refine (rpow_le_tangent hs.le (by positivity) ((div_le_one (by positivity)).2 (hl1 i))).trans (le_of_eq ?_)
        field_simp; ring
    _ = _ := by rw [← rpow_sum_of_pos hs, Finset.sum_neg_distrib, htr, Finset.sum_div]

theorem laplace_std (C : Matrix (Fin n) (Fin n) ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s)
    (h1 : n * τ ≤ ∑ a, ∑ b, C a b ^ 2) (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) :
    ∫ z, exp (-(s * seen C z)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      (1 + 2 * s * τ ^ 2) ^ (-(n / (2 * τ)) : ℝ) := by
  refine (laplace_general C hτ (by positivity) h2).2.trans
    (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (neg_le_neg ?_))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * τ by positivity)]

theorem laplace_block (C : Matrix (Fin n) (Fin n) ℝ) {τ s : ℝ} (v : ℝ≥0) (hτ : 0 < τ) (hs : 0 ≤ s)
    (h1 : n * τ ≤ ∑ a, ∑ b, C a b ^ 2) (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) :
    ∫ z, exp (-(s * seen C z)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v) ≤
      (1 + 2 * (s * v) * τ ^ 2) ^ (-(n / (2 * τ)) : ℝ) := by
  have hv : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp
  have hm : Measurable fun z : Fin n → ℝ => exp (-(s * seen C z)) := by unfold seen; fun_prop
  rw [hv, ← Measure.pi_map_pi (fun _ => Measurable.aemeasurable (by fun_prop)),
    integral_map (Measurable.aemeasurable (by fun_prop)) hm.aestronglyMeasurable]
  simp_rw [seen_smul, sq_sqrt v.coe_nonneg, ← mul_assoc]
  have := laplace_std C hτ (s := s * v) (by positivity) h1 h2
  simpa only [mul_assoc] using this

end LowerBounds.Reject.Gauss
