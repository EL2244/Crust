import Rime.Proof.Lemmas.Hints.Defs

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace ENNReal

namespace Rime.Lemmas.Hints.H3

set_option linter.unusedSectionVars false

section Linear

variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

lemma inner_eq_dot (x y : E ι) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

lemma inner_mv (M : Matrix κ ι ℝ) (x : E ι) (t : E κ) : ⟪mv M x, t⟫ = ⟪x, mv Mᵀ t⟫ := by
  rw [inner_eq_dot, inner_eq_dot, mv_ofLp, mv_ofLp, mulVec_transpose, dotProduct_comm,
    dotProduct_mulVec, dotProduct_comm]

lemma psd_conj {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    (A * S * Aᵀ).PosSemidef := by
  simpa using hS.mul_mul_conjTranspose_same A

lemma quad_conj (A : Matrix α ι ℝ) (C : Matrix β ι ℝ) (S : Matrix ι ι ℝ) (s : α → ℝ) (t : β → ℝ) :
    (Aᵀ *ᵥ s) ⬝ᵥ S *ᵥ (Cᵀ *ᵥ t) = s ⬝ᵥ (A * S * Cᵀ) *ᵥ t := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

lemma charFun_map' {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure X) {f : X → F} (hf : Measurable f) (t : F) :
    charFun (μ.map f) t = ∫ x, exp (⟪f x, t⟫ * I) ∂μ := by
  rw [charFun_apply, integral_map hf.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

theorem map_mv {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ : E ι) (A : Matrix α ι ℝ) :
    (N μ S).map (mv A) = N (mv A μ) (A * S * Aᵀ) := by
  have : IsProbabilityMeasure ((N μ S).map (mv A)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have key : charFun ((N μ S).map (mv A)) t = charFun (N μ S) (mv Aᵀ t) := by
    rw [charFun_map' _ (mv A).continuous.measurable, charFun_apply]
    simp only [inner_mv]
  rw [key, charFun_multivariateGaussian hS, charFun_multivariateGaussian (psd_conj hS A)]
  congr 1
  rw [mv_ofLp, quad_conj, inner_mv, transpose_transpose]

end Linear

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def dsq (w : ι → ℝ) : Matrix ι ι ℝ := diagonal fun i => w i ^ 2

end Core

section Rounded

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def toE (z : ι → ℤ) : E ι := WithLp.toLp 2 fun i => (z i : ℝ)

variable {𝒜 G : Type} [MeasurableSpace 𝒜] [Countable 𝒜] [MeasurableSingletonClass 𝒜]
  [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

noncomputable def unif (G : Type) [MeasurableSpace G] : Measure G := uniformOn Set.univ

instance : IsProbabilityMeasure (unif G) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

instance : (unif G).IsAddRightInvariant := by
  unfold unif uniformOn ProbabilityTheory.cond
  rw [Measure.restrict_univ]
  infer_instance

end Rounded

end Rime.Lemmas.Hints.H3
