import Graupel.Proof.Rejection.ChaosWick2
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset WithLp
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Wick

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mulVec_orth (O : Matrix ι ι ℝ) (hO : O * Oᵀ = 1) (x : ι → ℝ) : Oᵀ *ᵥ (O *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_eq_one_comm.mp hO, one_mulVec]

lemma mulVec_orth' (O : Matrix ι ι ℝ) (hO : O * Oᵀ = 1) (x : ι → ℝ) : O *ᵥ (Oᵀ *ᵥ x) = x := by
  rw [mulVec_mulVec, hO, one_mulVec]

noncomputable def rotE (O : Matrix ι ι ℝ) (hO : O * Oᵀ = 1) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  (LinearEquiv.ofLinear (Matrix.toLpLin 2 2 O) (Matrix.toLpLin 2 2 Oᵀ)
    (LinearMap.ext fun x => by
      apply WithLp.ofLp_injective
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      exact mulVec_orth' O hO _)
    (LinearMap.ext fun x => by
      apply WithLp.ofLp_injective
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      exact mulVec_orth O hO _)).isometryOfInner fun x y => by
    show inner ℝ (Matrix.toLpLin 2 2 O x) (Matrix.toLpLin 2 2 O y) = inner ℝ x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_orth O hO]

theorem gauss_rot_inv (O : Matrix ι ι ℝ) (hO : O * Oᵀ = 1) :
    MeasurePreserving (fun x : ι → ℝ => O *ᵥ x) (gaussian ι) (gaussian ι) := by
  have hmeas : Measurable (fun x : ι → ℝ => O *ᵥ x) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  refine ⟨hmeas, ?_⟩
  have hT : Measurable (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := WithLp.measurable_toLp 2 (ι → ℝ)
  have hF : Measurable (ofLp : EuclideanSpace ℝ ι → ι → ℝ) := WithLp.measurable_ofLp 2 (ι → ℝ)
  have hR : Measurable (rotE O hO) := (rotE O hO).continuous.measurable
  have h1 : (gaussian ι).map (toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := by
    unfold gaussian
    exact map_pi_eq_stdGaussian
  have hγ : gaussian ι = (stdGaussian (EuclideanSpace ℝ ι)).map ofLp := by
    rw [← h1, Measure.map_map hF hT]
    have : (ofLp ∘ toLp 2 : (ι → ℝ) → ι → ℝ) = id := funext fun x => rfl
    rw [this, Measure.map_id]
  calc (gaussian ι).map (fun x => O *ᵥ x)
      = ((stdGaussian (EuclideanSpace ℝ ι)).map ofLp).map (fun x => O *ᵥ x) := by rw [← hγ]
    _ = (stdGaussian (EuclideanSpace ℝ ι)).map ((fun x => O *ᵥ x) ∘ ofLp) := Measure.map_map hmeas hF
    _ = (stdGaussian (EuclideanSpace ℝ ι)).map (ofLp ∘ rotE O hO) := by
        congr 1
    _ = ((stdGaussian (EuclideanSpace ℝ ι)).map (rotE O hO)).map ofLp := (Measure.map_map hF hR).symm
    _ = (stdGaussian (EuclideanSpace ℝ ι)).map ofLp := by rw [stdGaussian_map]
    _ = gaussian ι := hγ.symm

theorem gauss_flip_inv (ε : ι → Bool) : MeasurePreserving (Graupel.Rejection.Abstract.flip ε) (gaussian ι) (gaussian ι) := by
  have h : Graupel.Rejection.Abstract.flip ε = fun y => dg ε *ᵥ y := funext (flip_eq_mulVec ε)
  rw [h]
  exact gauss_rot_inv (dg ε) (dg_mul_transpose ε)

theorem contract (U : Matrix ι ι ℝ) (g : (ι → ℝ) → ℝ) (hU : Uᵀ * U = 1) (hg : MemLp g 2 (gaussian ι)) :
    MemLp (Pi (rot U g)) 2 (gaussian ι) ∧ ∫ y, Pi (rot U g) y ^ 2 ∂(gaussian ι) ≤ ∫ x, g x ^ 2 ∂(gaussian ι) := by
  have hNpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hcard : ((Finset.univ : Finset (ι → Bool)).card : ℝ) = 2 ^ Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hmp : ∀ ε : ι → Bool, MeasurePreserving (fun y => (Uᵀ * dg ε) *ᵥ y) (gaussian ι) (gaussian ι) :=
    fun ε => gauss_rot_inv _ (orth_UtD U hU ε)
  have hPi : Pi (rot U g) = fun y => (∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y)) / 2 ^ Fintype.card ι := by
    funext y
    show (∑ ε : ι → Bool, g (Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y)) / 2 ^ Fintype.card ι = _
    congr 1
    refine sum_congr rfl fun ε _ => ?_
    rw [flip_eq_mulVec, mulVec_mulVec]
  have hm : ∀ ε, MemLp (fun y => g ((Uᵀ * dg ε) *ᵥ y)) 2 (gaussian ι) := fun ε =>
    hg.comp_measurePreserving (hmp ε)
  have hsq : ∀ ε : ι → Bool, ∫ y, g ((Uᵀ * dg ε) *ᵥ y) ^ 2 ∂(gaussian ι) = ∫ x, g x ^ 2 ∂(gaussian ι) := by
    intro ε
    have hA : AEStronglyMeasurable (fun x => g x ^ 2) ((gaussian ι).map (fun y => (Uᵀ * dg ε) *ᵥ y)) := by
      rw [(hmp ε).map_eq]
      exact hg.aestronglyMeasurable.pow 2
    have := integral_map (hmp ε).measurable.aemeasurable hA
    rw [(hmp ε).map_eq] at this
    exact this.symm
  have hmem : MemLp (Pi (rot U g)) 2 (gaussian ι) := by
    rw [hPi]
    have e : (fun y => (∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y)) / 2 ^ Fintype.card ι) =
        fun y => ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y) := by
      funext y
      rw [div_eq_inv_mul]
    rw [e]
    have h1 : MemLp (fun y => ∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y)) 2 (gaussian ι) :=
      memLp_finsetSum (f := fun ε y => g ((Uᵀ * dg ε) *ᵥ y)) Finset.univ fun ε _ => hm ε
    exact MemLp.const_mul h1 _
  refine ⟨hmem, ?_⟩
  have hint_sq : ∀ ε : ι → Bool, Integrable (fun y => g ((Uᵀ * dg ε) *ᵥ y) ^ 2) (gaussian ι) :=
    fun ε => (hm ε).integrable_sq
  calc ∫ y, Pi (rot U g) y ^ 2 ∂(gaussian ι)
      ≤ ∫ y, (∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y) ^ 2) / 2 ^ Fintype.card ι ∂(gaussian ι) := by
        have hI : Integrable (fun y => ∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y) ^ 2) (gaussian ι) :=
          integrable_finsetSum (f := fun ε y => g ((Uᵀ * dg ε) *ᵥ y) ^ 2) _ fun ε _ => hint_sq ε
        refine integral_mono hmem.integrable_sq (hI.div_const _) fun y => ?_
        rw [hPi]
        dsimp only
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ι → Bool)))
          (f := fun ε => g ((Uᵀ * dg ε) *ᵥ y))
        rw [hcard] at hcs
        rw [div_pow, div_le_div_iff₀ (by positivity) hNpos]
        have h2 := mul_le_mul_of_nonneg_right hcs hNpos.le
        calc (∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y)) ^ 2 * 2 ^ Fintype.card ι
            ≤ 2 ^ Fintype.card ι * (∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y) ^ 2) * 2 ^ Fintype.card ι := h2
          _ = (∑ ε : ι → Bool, g ((Uᵀ * dg ε) *ᵥ y) ^ 2) * (2 ^ Fintype.card ι) ^ 2 := by ring
    _ = (∑ ε : ι → Bool, ∫ y, g ((Uᵀ * dg ε) *ᵥ y) ^ 2 ∂(gaussian ι)) / 2 ^ Fintype.card ι := by
        rw [integral_div, integral_finsetSum (f := fun ε y => g ((Uᵀ * dg ε) *ᵥ y) ^ 2) _
          fun ε _ => hint_sq ε]
    _ = ∫ x, g x ^ 2 ∂(gaussian ι) := by
        simp_rw [hsq]
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp

end Mldsa.LawG.Wick
