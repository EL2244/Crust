import Ml87.Glaze.Joined.Proof.Ripple.Defs
-- A copy of `Glaze.Joined.Proof.Ripple.Gauss` at the constants of ML-DSA-87.
/-! # Normal densities along columns that are orthogonal for the covariance -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
open Matrix
open Common.Lattice (form)

section Product
variable {ι X : Type} [Fintype ι] [MeasurableSpace X]
theorem lintegral_pi_prod (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ (fun i (x : ι → X) => f i (x i))
    (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => (hf i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)
theorem lintegral_pi_density (μ ν : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {ρ : ι → X → ℝ≥0∞}
    (hρ : ∀ i, Measurable (ρ i)) (h : ∀ i, ν i = (μ i).withDensity (ρ i)) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂Measure.pi ν = ∫⁻ x, (∏ i, ρ i (x i)) * F x ∂Measure.pi μ := by
  have m : Measurable fun x : ι → X => ∏ i, ρ i (x i) := Finset.measurable_prod _ fun i _ => (hρ i).comp (measurable_pi_apply i)
  have e : Measure.pi ν = (Measure.pi μ).withDensity fun x => ∏ i, ρ i (x i) := Measure.pi_eq fun s hs => by
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have : (Set.univ.pi s).indicator (fun x : ι → X => ∏ i, ρ i (x i)) = fun x => ∏ i, (s i).indicator (ρ i) (x i) := funext fun x => by
      by_cases c : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem c]; exact prod_congr rfl fun i _ => (Set.indicator_of_mem (c i trivial) _).symm
      · rw [Set.indicator_of_notMem c]
        obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using c
        exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
    rw [this, lintegral_pi_prod μ fun i => (hρ i).indicator (hs i)]
    exact prod_congr rfl fun i _ => by rw [h, withDensity_apply _ (hs i), lintegral_indicator (hs i)]
  rw [e, lintegral_withDensity_eq_lintegral_mul _ m hF]; rfl
end Product
/-- A normal distribution on the line, by its density against the standard one. -/
theorem gaussian_density (m : ℝ) {v : ℝ} (hv : 0 < v) :
    gaussianReal m v.toNNReal = (gaussianReal 0 1).withDensity fun x => .ofReal ((√v)⁻¹ * exp (x ^ 2 / 2 - (x - m) ^ 2 / (2 * v))) := by
  rw [gaussianReal_of_var_ne_zero _ (by simpa using hv), gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF ..) (by fun_prop)]
  congr 1; funext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), gaussianPDFReal, gaussianPDFReal, Real.coe_toNNReal _ hv.le,
    NNReal.coe_one, mul_mul_mul_comm, ← exp_add, mul_one, sqrt_mul (x := 2 * π) (by positivity), mul_inv]
  congr 3; ring

variable {d n : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin d) (Fin n) ℝ} {g : Fin n → ℝ}
/-- The columns of `M` are orthogonal for `S⁻¹`, with the squared lengths `g`. -/
structure Frame (S : Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin n) ℝ) (g : Fin n → ℝ) : Prop where
  pos : S.PosDef
  diag : Mᵀ * S⁻¹ * M = diagonal g
/-- `Mᵀ S⁻¹ u`, and `S - M e Mᵀ`. -/
def coords (S : Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin n) ℝ) (u : Fin d → ℝ) : Fin n → ℝ := Mᵀ *ᵥ S⁻¹ *ᵥ u
def less (S : Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin n) ℝ) (e : Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ := S - M * diagonal e * Mᵀ
theorem dot_wide (M : Matrix (Fin d) (Fin n) ℝ) (a : Fin d → ℝ) (r : Fin n → ℝ) : a ⬝ᵥ M *ᵥ r = Mᵀ *ᵥ a ⬝ᵥ r := by
  rw [dotProduct_mulVec, mulVec_transpose]
namespace Frame
variable (h : Frame S M g)
include h
theorem unit : IsUnit S.det := h.pos.det_pos.ne'.isUnit
theorem symm (u v : Fin d → ℝ) : u ⬝ᵥ S⁻¹ *ᵥ v = v ⬝ᵥ S⁻¹ *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, symm_of h.pos, dotProduct_comm]
theorem coords_wide (r : Fin n → ℝ) (j : Fin n) : coords S M (M *ᵥ r) j = g j * r j := by
  rw [coords, mulVec_mulVec, mulVec_mulVec, h.diag, mulVec_diagonal]
theorem coords_sub (u : Fin d → ℝ) (r : Fin n → ℝ) (j : Fin n) : coords S M (u - M *ᵥ r) j = coords S M u j - g j * r j := by
  rw [← h.coords_wide, coords, coords, coords, mulVec_sub, mulVec_sub]; rfl
theorem form_sub (u : Fin d → ℝ) (r : Fin n → ℝ) : form S⁻¹ (u - M *ᵥ r) = form S⁻¹ u - ∑ j, (2 * r j * coords S M u j - g j * r j ^ 2) := by
  have a (v : Fin d → ℝ) : (M *ᵥ r) ⬝ᵥ S⁻¹ *ᵥ v = ∑ j, r j * coords S M v j := by
    rw [dotProduct_comm, dot_wide, dotProduct_comm]; rfl
  simp only [form, mulVec_sub, sub_dotProduct, dotProduct_sub, h.symm u (M *ᵥ r), a, h.coords_wide, sum_sub_distrib]
  simp only [mul_assoc, ← mul_sum, sq, mul_left_comm (g _)]; ring
theorem form_nonneg (u : Fin d → ℝ) : 0 ≤ form S⁻¹ u := by
  simpa [form] using h.pos.inv.posSemidef.dotProduct_mulVec_nonneg u
theorem nonneg (j : Fin n) : 0 ≤ g j := by
  have := h.form_nonneg (0 - M *ᵥ Pi.single j 1)
  rw [h.form_sub, Fintype.sum_eq_single j fun i hi => by simp [hi]] at this
  simpa [form, coords] using this
/-- `M e Mᵀ` lies below `l S` if each `e g` is at most `l`. -/
theorem above {e : Fin n → ℝ} {l : ℝ} (l0 : 0 < l) (he : ∀ j, e j * g j ≤ l) : (less S M e - (1 - l) • S).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun ξ => ?_
  · simp only [IsHermitian, less, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, transpose_mul, transpose_transpose, diagonal_transpose,
      symm_of h.pos, Matrix.mul_assoc]
  · set a := Mᵀ *ᵥ ξ with ha
    have b := h.form_nonneg (S *ᵥ ξ - M *ᵥ fun j => max (e j) 0 * a j / l)
    have c : S⁻¹ *ᵥ S *ᵥ ξ = ξ := by rw [mulVec_mulVec, nonsing_inv_mul _ h.unit, one_mulVec]
    rw [h.form_sub, form, coords, c, ← ha, dotProduct_comm] at b
    have q : ξ ⬝ᵥ (M * diagonal e * Mᵀ) *ᵥ ξ = ∑ j, e j * a j ^ 2 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dot_wide, ← ha]
      exact sum_congr rfl fun j _ => by rw [mulVec_diagonal]; ring
    have s : (∑ j, e j * a j ^ 2) / l ≤ ∑ j, (2 * (max (e j) 0 * a j / l) * a j - g j * (max (e j) 0 * a j / l) ^ 2) := by
      rw [sum_div]
      refine sum_le_sum fun j _ => ?_
      have g0 := h.nonneg j
      have p : max (e j) 0 * g j ≤ l := by rw [max_mul_of_nonneg _ _ g0, zero_mul]; exact max_le (he j) l0.le
      have e1 := le_max_left (e j) 0; have e0 := le_max_right (e j) 0
      generalize max (e j) 0 = x at *
      have : 0 ≤ (x - e j) * a j ^ 2 / l + x * (l - x * g j) * a j ^ 2 / l ^ 2 := by have := sub_nonneg.2 e1; have := sub_nonneg.2 p; positivity
      refine sub_nonneg.1 (this.trans_eq ?_)
      field_simp; ring
    rw [div_le_iff₀ l0] at s
    rw [star_trivial, less, sub_mulVec, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, q, smul_eq_mul]
    nlinarith
theorem less_pos {e : Fin n → ℝ} {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (he : ∀ j, e j * g j ≤ l) : (less S M e).PosDef := by
  have := (h.pos.smul (sub_pos.2 l1)).add_posSemidef (h.above l0 he)
  rwa [add_sub_cancel] at this
theorem less_inv {e : Fin n → ℝ} (he : ∀ j, e j * g j < 1) :
    (less S M e)⁻¹ = S⁻¹ + S⁻¹ * M * diagonal (fun j => e j / (1 - e j * g j)) * Mᵀ * S⁻¹ := by
  refine inv_eq_right_inv ?_
  set F := diagonal fun j => e j / (1 - e j * g j) with hF
  have k : F - diagonal e - diagonal e * diagonal g * F = 0 := by
    rw [hF, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_sub, diagonal_sub, ← diagonal_zero]
    refine congrArg _ (funext fun j => ?_)
    have := (sub_pos.2 (he j)).ne'
    field_simp; ring
  calc less S M e * (S⁻¹ + S⁻¹ * M * F * Mᵀ * S⁻¹)
      = S * S⁻¹ + (S * S⁻¹) * (M * F * Mᵀ * S⁻¹) - M * diagonal e * Mᵀ * S⁻¹ - M * (diagonal e * (Mᵀ * S⁻¹ * M) * F) * Mᵀ * S⁻¹ := by
        simp only [less, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 1 + M * (F - diagonal e - diagonal e * diagonal g * F) * Mᵀ * S⁻¹ := by
        rw [mul_nonsing_inv _ h.unit, h.diag, Matrix.one_mul]
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    _ = 1 := by rw [k]; simp
theorem less_det (e : Fin n → ℝ) : (less S M e).det = S.det * ∏ j, (1 - e j * g j) := by
  have : less S M e = S * (1 - (S⁻¹ * M) * (diagonal e * Mᵀ)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc S, mul_nonsing_inv _ h.unit, Matrix.one_mul, less, Matrix.mul_assoc]
  rw [this, det_mul, det_one_sub_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, h.diag, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub, det_diagonal]
theorem coords_less {e : Fin n → ℝ} (he : ∀ j, e j * g j < 1) (u : Fin d → ℝ) (j : Fin n) :
    coords (less S M e) M u j = coords S M u j / (1 - e j * g j) := by
  rw [coords, h.less_inv he, add_mulVec, mulVec_add, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  show coords S M u j + coords S M (M *ᵥ (diagonal _ *ᵥ coords S M u)) j = _
  have := (sub_pos.2 (he j)).ne'
  rw [h.coords_wide, mulVec_diagonal, eq_div_iff this, add_mul, mul_assoc (g j), mul_right_comm (_ / _), div_mul_cancel₀ _ this]; ring
theorem form_less {e : Fin n → ℝ} (he : ∀ j, e j * g j < 1) (u : Fin d → ℝ) :
    form (less S M e)⁻¹ u = form S⁻¹ u + ∑ j, e j / (1 - e j * g j) * coords S M u j ^ 2 := by
  rw [form, h.less_inv he, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h.symm u (M *ᵥ _), dotProduct_comm (M *ᵥ _), dot_wide M]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [mulVec_diagonal, coords]; ring
/-- The density with the covariance `S - M e Mᵀ` around `M r`, against the density with `S`. -/
theorem normal_less {e : Fin n → ℝ} (he : ∀ j, e j * g j < 1) (u : Fin d → ℝ) (r : Fin n → ℝ) : JointTest.normal (less S M e) (u - M *ᵥ r) =
    JointTest.normal S u * ∏ j, (√(1 - e j * g j))⁻¹ * exp (r j * coords S M u j - g j * r j ^ 2 / 2 - e j / (1 - e j * g j) * (coords S M u j - g j * r j) ^ 2 / 2) := by
  rw [JointTest.normal, JointTest.normal, h.form_less he, h.form_sub, h.less_det, prod_mul_distrib, ← exp_sum, prod_inv_distrib, ← Real.sqrt_prod _ fun j _ => (sub_pos.2 (he j)).le,
    ← mul_assoc _ S.det, sqrt_mul (mul_pos (by positivity) h.pos.det_pos).le, mul_comm (_⁻¹), ← div_eq_mul_inv, div_mul_div_comm, ← exp_add]
  congr 2
  simp only [h.coords_sub, sum_sub_distrib, ← sum_div, mul_assoc, ← mul_sum]; ring
/-- The vector `x`, given `u = M x` plus noise of covariance `S - M Mᵀ`. -/
theorem conditional (hg : ∀ j, g j < 1) (u : Fin d → ℝ) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, .ofReal (JointTest.normal (less S M 1) (u - M *ᵥ x.ofLp)) * F x.ofLp ∂stdGaussian (Vec n) =
      .ofReal (JointTest.normal S u) * ∫⁻ x, F x ∂Measure.pi fun j => gaussianReal (coords S M u j) (1 - g j).toNNReal := by
  rw [lintegral_pi_density (fun _ => gaussianReal 0 1) _ (fun j => by fun_prop) (fun j => gaussian_density _ (sub_pos.2 (hg j))) hF, ← map_pi_eq_stdGaussian,
    lintegral_map (f := fun x : Vec n => .ofReal (JointTest.normal (less S M 1) (u - M *ᵥ x.ofLp)) * F x.ofLp) (((measurable_normal_sub _ M).comp (f := fun x : Vec n => (u, x)) (by fun_prop)).mul (hF.comp (by fun_prop))) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, ← ENNReal.ofReal_mul (normal_nonneg ..), h.normal_less (by simpa using hg)]
  congr 3
  refine prod_congr rfl fun j _ => ?_
  have := (sub_pos.2 (hg j)).ne'
  simp only [Pi.one_apply, one_mul]
  congr 2; field_simp; ring
/-- A normal density times a normal weight on the coordinates is a multiple of a normal density. -/
theorem tilted {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) (a : Fin n → ℝ) (u : Fin d → ℝ) :
    JointTest.normal S u * ∏ j, exp (-(D j * (a j + coords S M u j) ^ 2) / 2) =
      (∏ j, (√(1 + D j * g j))⁻¹ * exp (-(D j * a j ^ 2) / (2 * (1 + D j * g j)))) *
        JointTest.normal (less S M fun j => D j / (1 + D j * g j)) (u - M *ᵥ fun j => -(D j * a j) / (1 + D j * g j)) := by
  have p (j) : 0 < 1 + D j * g j := by have := hD j; have := h.nonneg j; positivity
  have e (j) : 1 - D j / (1 + D j * g j) * g j = (1 + D j * g j)⁻¹ := by have := (p j).ne'; field_simp; ring
  rw [h.normal_less fun j => sub_pos.1 (by rw [e]; exact inv_pos.2 (p j)), mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have := (p j).ne'
  rw [e, sqrt_inv, inv_inv, mul_mul_mul_comm, inv_mul_cancel₀ (sqrt_pos.2 (p j)).ne', one_mul, ← exp_add]
  congr 1; field_simp; ring
/-- The frame of the wider covariance `S + t M Mᵀ`, with the same coordinates. -/
theorem widen {t : ℝ} (ht : 0 ≤ t) : Frame (less S M fun _ => -t) (M * diagonal fun j => 1 + t * g j) (fun j => g j * (1 + t * g j)) ∧
    ∀ u, coords (less S M fun _ => -t) (M * diagonal fun j => 1 + t * g j) u = coords S M u := by
  have p (j) : 0 < 1 + t * g j := by have := h.nonneg j; positivity
  have he (j) : -t * g j < 1 := by linarith [p j]
  have c (u) : coords (less S M fun _ => -t) (M * diagonal fun j => 1 + t * g j) u = coords S M u := funext fun j => by
    rw [coords, transpose_mul, diagonal_transpose, ← mulVec_mulVec, mulVec_diagonal]
    show _ * coords _ M u j = _
    have := (p j).ne'
    rw [h.coords_less he, neg_mul, sub_neg_eq_add]; field_simp
  refine ⟨⟨h.less_pos (l := 1 / 2) (by norm_num) (by norm_num) fun j => by nlinarith [h.nonneg j], ?_⟩, c⟩
  refine (toLin'.injective (LinearMap.ext fun r => funext fun j => ?_))
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  show coords _ _ _ j = _
  rw [c, ← mulVec_mulVec, h.coords_wide, mulVec_diagonal, mulVec_diagonal, mul_assoc]
end Frame
/-- A rotation keeps the standard normal distribution. -/
theorem lintegral_rotate {U : Matrix (Fin n) (Fin n) ℝ} (u1 : U * Uᵀ = 1) (u2 : Uᵀ * U = 1) {F : Vec n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂stdGaussian (Vec n) = ∫⁻ x, F (WithLp.toLp 2 (U *ᵥ x.ofLp)) ∂stdGaussian (Vec n) := by
  let l : Vec n ≃ₗ[ℝ] Vec n := .ofLinear (toEuclideanLin U) (toEuclideanLin Uᵀ)
    (LinearMap.ext fun x => by simp [toLpLin_apply, mulVec_mulVec, u1]) (LinearMap.ext fun x => by simp [toLpLin_apply, mulVec_mulVec, u2])
  let f : Vec n ≃ₗᵢ[ℝ] Vec n := l.isometryOfInner fun x y => by
    show Inner.inner ℝ (WithLp.toLp 2 (U *ᵥ x.ofLp) : Vec n) (WithLp.toLp 2 (U *ᵥ y.ofLp)) = _
    rw [inner_vec, inner_vec, dot_wide, mulVec_mulVec, u2, one_mulVec]
  conv_lhs => rw [← stdGaussian_map f]
  rw [lintegral_map hF f.continuous.measurable]; rfl
/-- Some rotation of the columns gives a frame. -/
theorem exists_frame (hS : S.PosDef) (M : Matrix (Fin d) (Fin n) ℝ) : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ Frame S (M * U) g := by
  have H : (Mᵀ * S⁻¹ * M).IsHermitian := by
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, transpose_nonsing_inv, symm_of hS, Matrix.mul_assoc]
  have u1 : (H.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * (H.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose] using H.eigenvectorUnitary.2.2
  have u2 : (H.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * (H.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa [star_eq_conjTranspose] using H.eigenvectorUnitary.2.1
  refine ⟨H.eigenvectorUnitary, H.eigenvalues, u1, u2, hS, ?_⟩
  have := H.conjStarAlgAut_star_eigenvectorUnitary
  simpa [star_eq_conjTranspose, Matrix.mul_assoc, Function.comp_def] using this

end Glaze.Game.Joined.Rip
