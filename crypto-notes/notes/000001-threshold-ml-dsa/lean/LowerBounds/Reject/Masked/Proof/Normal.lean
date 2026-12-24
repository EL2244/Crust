import LowerBounds.Reject.Masked.Statement
import LowerBounds.Reject.Gauss.Proof.Vector
/-! # Standard normal vectors: resampling, smoothing and shifts -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

/-- Euclidean space with coordinates in `α`. -/
abbrev Euc (α : Type) := EuclideanSpace ℝ α

/-- The standard normal distribution. -/
abbrev normal (α : Type) [Fintype α] : Measure (Euc α) := stdGaussian (Euc α)

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- The vector `x` with its part in `U` taken from `y`. -/
def mix (U : Submodule ℝ (Euc α)) (x y : Euc α) : Euc α := x - U.starProjection x + U.starProjection y

/-- The squared entries of a linear map, summed. -/
def frob (B : Euc β →L[ℝ] Euc α) : ℝ := ∑ i, ‖B (EuclideanSpace.basisFun β ℝ i)‖ ^ 2

/-- The density at `z` of a standard normal shifted by `Bᵀ g`, over the standard normal density. -/
def ratio (B : Euc β →L[ℝ] Euc α) (z : Euc β) (g : Euc α) : ℝ := exp (⟪B z, g⟫_ℝ - ‖B.adjoint g‖ ^ 2 / 2)

/-- The mean of `F` at a normal vector of correlation `ρ` with `g`. -/
def smooth (ρ : ℝ) (F : Euc α → ℝ≥0∞) (g : Euc α) : ℝ≥0∞ := ∫⁻ y, F (ρ • g + √(1 - ρ ^ 2) • y) ∂normal α

theorem measurable_mix (U : Submodule ℝ (Euc α)) : Measurable fun p : Euc α × Euc α => mix U p.1 p.2 := by
  unfold mix; fun_prop

namespace Char

/-- The characteristic function of one normal vector. -/
theorem one {f : Euc α → ℝ} (t : Euc α) (h : ∀ x, f x = ⟪x, t⟫_ℝ) :
    ∫ x, Complex.exp (f x * Complex.I) ∂normal α = Complex.exp ((-‖t‖ ^ 2 / 2 : ℝ) : ℂ) := by
  simp_rw [h]
  rw [← charFun_apply, charFun_stdGaussian]; push_cast; rfl

/-- The characteristic function of two independent normal vectors. -/
theorem two {f : Euc α × Euc β → ℝ} (s : Euc α) (t : Euc β) (h : ∀ p, f p = ⟪p.1, s⟫_ℝ + ⟪p.2, t⟫_ℝ) :
    ∫ p, Complex.exp (f p * Complex.I) ∂(normal α).prod (normal β) =
      Complex.exp ((-(‖s‖ ^ 2 + ‖t‖ ^ 2) / 2 : ℝ) : ℂ) := by
  simp_rw [h, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : Euc α => Complex.exp ((⟪x, s⟫_ℝ : ℝ) * Complex.I))
    (fun x : Euc β => Complex.exp ((⟪x, t⟫_ℝ : ℝ) * Complex.I)), one s fun _ => rfl, one t fun _ => rfl, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- A map of pairs whose transpose keeps lengths keeps the distribution of two normal vectors. -/
theorem preserving {f : Euc α × Euc α → Euc α × Euc α} (hf : Measurable f)
    (h : ∀ s t : Euc α, ∃ s' t' : Euc α, ‖s'‖ ^ 2 + ‖t'‖ ^ 2 = ‖s‖ ^ 2 + ‖t‖ ^ 2 ∧
      ∀ p, ⟪(f p).1, s⟫_ℝ + ⟪(f p).2, t⟫_ℝ = ⟪p.1, s'⟫_ℝ + ⟪p.2, t'⟫_ℝ) :
    MeasurePreserving f ((normal α).prod (normal α)) ((normal α).prod (normal α)) := by
  refine ⟨hf, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := (normal α).prod (normal α)) hf.aemeasurable).2 inferInstance
  refine charFun_eq_prod_iff.1 fun t => ?_
  obtain ⟨s', t', h1, h2⟩ := h t.ofLp.1 t.ofLp.2
  rw [Measure.map_map (by fun_prop) hf, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    two s' t' fun p => by simpa [WithLp.prod_inner_apply] using h2 p, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add, h1]
  congr 1; push_cast; ring

end Char

/-- A linear image of two independent normal vectors is normal if the covariances add up to the identity. -/
theorem map_add (A : Euc α →L[ℝ] Euc γ) (A' : Euc β →L[ℝ] Euc γ)
    (h : ∀ t, ‖A.adjoint t‖ ^ 2 + ‖A'.adjoint t‖ ^ 2 = ‖t‖ ^ 2) :
    ((normal α).prod (normal β)).map (fun p => A p.1 + A' p.2) = normal γ := by
  have hm : Measurable fun p : Euc α × Euc β => A p.1 + A' p.2 := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := (normal α).prod (normal β)) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), Char.two (A.adjoint t) (A'.adjoint t) fun p => by
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right],
    charFun_stdGaussian, h]
  push_cast; rfl

theorem inner_mix (U : Submodule ℝ (Euc α)) (x y s : Euc α) :
    ⟪mix U x y, s⟫_ℝ = ⟪x, s - U.starProjection s⟫_ℝ + ⟪y, U.starProjection s⟫_ℝ := by
  rw [mix, inner_add_left, inner_sub_left, inner_sub_right, U.inner_starProjection_left_eq_right,
    U.inner_starProjection_left_eq_right]

theorem norm_sq_mix (U : Submodule ℝ (Euc α)) (x y : Euc α) :
    ‖mix U x y‖ ^ 2 = ‖x - U.starProjection x‖ ^ 2 + ‖U.starProjection y‖ ^ 2 := by
  rw [mix, norm_add_sq_real, U.starProjection_inner_eq_zero x _ (U.starProjection_apply_mem y)]; ring

/-- Two normal vectors that trade their parts in `U` stay independent and normal. -/
theorem preserving_mix (U : Submodule ℝ (Euc α)) : MeasurePreserving (fun p : Euc α × Euc α => (mix U p.1 p.2, mix U p.2 p.1))
    ((normal α).prod (normal α)) ((normal α).prod (normal α)) := by
  refine Char.preserving ((measurable_mix U).prodMk ((measurable_mix U).comp measurable_swap)) fun s t =>
    ⟨mix U s t, mix U t s, ?_, fun p => ?_⟩
  · have e : ∀ x : Euc α, mix U x x = x := fun x => sub_add_cancel _ _
    rw [norm_sq_mix, norm_sq_mix, ← congrArg (‖·‖ ^ 2) (e s), ← congrArg (‖·‖ ^ 2) (e t), norm_sq_mix, norm_sq_mix]; ring
  · rw [inner_mix, inner_mix, mix, mix, inner_add_right, inner_add_right]; ring

/-- A reflection of two normal vectors. -/
theorem preserving_turn {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) :
    MeasurePreserving (fun p : Euc α × Euc α => (ρ • p.1 + σ • p.2, σ • p.1 - ρ • p.2))
      ((normal α).prod (normal α)) ((normal α).prod (normal α)) := by
  refine Char.preserving (by fun_prop) fun s t => ⟨ρ • s + σ • t, σ • s - ρ • t, ?_, fun p => ?_⟩
  · simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow,
      Real.norm_eq_abs, sq_abs]
    linear_combination (‖s‖ ^ 2 + ‖t‖ ^ 2) * h
  · simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    ring

theorem charFun_centred (v t : ℝ) : charFun (gaussianReal 0 (v ^ 2).toNNReal) t = Complex.exp ((-(t * v) ^ 2 / 2 : ℝ) : ℂ) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg v)]
  congr 1; push_cast; ring

/-- One linear form is normal. -/
theorem map_inner (v : Euc α) : (normal α).map (fun g => ⟪v, g⟫_ℝ) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  have hm : Measurable fun g : Euc α => ⟪v, g⟫_ℝ := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := normal α) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), Char.one (t • v) fun x => by
    rw [real_inner_smul_right, real_inner_comm v x]; simp, charFun_centred, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The forms of orthogonal vectors are independent normals. -/
theorem map_inners {ι : Type} [Fintype ι] (v : ι → Euc α) (h : Pairwise fun i j => ⟪v i, v j⟫_ℝ = 0) :
    (normal α).map (fun g i => ⟪v i, g⟫_ℝ) = Measure.pi fun i => gaussianReal 0 (‖v i‖ ^ 2).toNNReal := by
  classical
  have hm : Measurable fun (g : Euc α) i => ⟪v i, g⟫_ℝ := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := normal α) hm.aemeasurable).2 inferInstance
  refine charFun_eq_pi_iff.1 fun t => ?_
  rw [Measure.map_map (by fun_prop) hm, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    Char.one (∑ i, t i • v i) fun x => by
      rw [PiLp.inner_apply, inner_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, real_inner_comm (v i) x]; simp]
  simp_rw [charFun_centred]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum, ← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => by
    rw [real_inner_smul_left, real_inner_smul_right, h hj.symm, mul_zero, mul_zero]) (by simp),
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- The forms of two orthogonal vectors, as a pair. -/
theorem map_inner_pair {v w : Euc α} (h : ⟪v, w⟫_ℝ = 0) : (normal α).map (fun g => (⟪v, g⟫_ℝ, ⟪w, g⟫_ℝ)) =
    (gaussianReal 0 (‖v‖ ^ 2).toNNReal).prod (gaussianReal 0 (‖w‖ ^ 2).toNNReal) := by
  have hm : Measurable fun g : Euc α => (⟪v, g⟫_ℝ, ⟪w, g⟫_ℝ) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := normal α) hm.aemeasurable).2 inferInstance
  refine charFun_eq_prod_iff.1 fun t => ?_
  rw [Measure.map_map (by fun_prop) hm, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    Char.one (t.ofLp.1 • v + t.ofLp.2 • w) fun x => by
      rw [WithLp.prod_inner_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm v x,
        real_inner_comm w x]; simp,
    charFun_centred, charFun_centred, ← Complex.exp_add, ← Complex.ofReal_add]
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, h]
  congr 2; ring

/-- The coordinates of a normal vector are independent standard normals. -/
theorem map_coords : (normal α).map (fun g i => g i) = Measure.pi fun _ => gaussianReal 0 1 := by
  rw [normal, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- A shift by `v` multiplies the density by `exp(⟨v, z⟩ - ‖v‖² / 2)`. -/
theorem lintegral_shift (v : Euc α) {F : Euc α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F (y + v) ∂normal α = ∫⁻ z, ENNReal.ofReal (exp (⟪v, z⟫_ℝ - ‖v‖ ^ 2 / 2)) * F z ∂normal α := by
  have hd : Measurable fun y : α → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i)) := by fun_prop
  rw [normal, ← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
    Gauss.pi_density (fun _ => 1) fun _ => one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop), ← lintegral_sub_right_eq_self _ v.ofLp]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  congr 2
  · rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.sum_div, ← Finset.sum_sub_distrib, exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [gaussianPDFReal, Pi.sub_apply, mul_assoc, ← exp_add]
    congr 2; simp; ring
  · ext i; simp

theorem frob_eq {ι : Type} [Fintype ι] (B : Euc β →L[ℝ] Euc α) (b : OrthonormalBasis ι ℝ (Euc β)) :
    ∑ i, ‖B (b i)‖ ^ 2 = ∑ k, ‖B.adjoint (EuclideanSpace.basisFun α ℝ k)‖ ^ 2 := by
  simp_rw [← (EuclideanSpace.basisFun α ℝ).sum_sq_inner_right (B _), ← b.sum_sq_inner_left (B.adjoint _),
    ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

/-- Some orthonormal basis has orthogonal images, whose squared lengths sum to `frob B`. -/
theorem exists_axes (B : Euc β →L[ℝ] Euc α) : ∃ b : OrthonormalBasis β ℝ (Euc β),
    (Pairwise fun i j => ⟪B (b i), B (b j)⟫_ℝ = 0) ∧ ∑ i, ‖B (b i)‖ ^ 2 = frob B := by
  classical
  have hs : ((B.adjoint ∘L B : Euc β →L[ℝ] Euc β) : Euc β →ₗ[ℝ] Euc β).IsSymmetric := fun x y => by
    simp [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hn : Module.finrank ℝ (Euc β) = Fintype.card β := finrank_euclideanSpace
  refine ⟨(hs.eigenvectorBasis hn).reindex (Fintype.equivFin β).symm, fun i j hij => ?_,
    (frob_eq B _).trans (frob_eq B _).symm⟩
  have e := hs.apply_eigenvectorBasis hn (Fintype.equivFin β j)
  simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  refine (congrArg _ e).trans ?_
  rw [inner_smul_right, (hs.eigenvectorBasis hn).orthonormal.inner_eq_zero ((Fintype.equivFin β).injective.ne hij), mul_zero]

theorem frob_adjoint (B : Euc β →L[ℝ] Euc α) : frob B.adjoint = frob B := (frob_eq B _).symm

end LowerBounds.Reject.Masked
