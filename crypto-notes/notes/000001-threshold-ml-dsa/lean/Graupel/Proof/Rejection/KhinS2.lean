import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.S2

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rot_inv (O : Matrix ι ι ℝ) (hO : Oᵀ * O = 1) :
    MeasurePreserving (fun x : ι → ℝ => O *ᵥ x) (gaussian ι) (gaussian ι) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    LinearEquiv.isometryOfInner
      (LinearEquiv.ofLinear (toEuclideanLin O) (toEuclideanLin Oᵀ)
        (by ext x i; simp [toLpLin_apply, hO'])
        (by ext x i; simp [toLpLin_apply, hO]))
      fun x y => by
        simp only [LinearEquiv.ofLinear_apply, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply,
          star_trivial]
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
  have hm : Measurable fun x : ι → ℝ => O *ᵥ x := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  refine ⟨hm, ?_⟩
  have h1 : (gaussian ι).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian
  have h2 : gaussian ι = (stdGaussian (EuclideanSpace ℝ ι)).map WithLp.ofLp := by
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  calc (gaussian ι).map (fun x => O *ᵥ x)
      = ((stdGaussian (EuclideanSpace ℝ ι)).map e).map WithLp.ofLp := by
        rw [h2, Measure.map_map hm (by fun_prop), Measure.map_map (by fun_prop) e.continuous.measurable]
        rfl
    _ = gaussian ι := by rw [stdGaussian_map e, ← h2]

omit [Fintype ι] [DecidableEq ι] in
theorem sgn_mul_self (ε : ι → Bool) (a : ι) : sign ε a * sign ε a = 1 := by
  unfold sign; split <;> simp

theorem flip_eq (ε : ι → Bool) (y : ι → ℝ) : Graupel.Rejection.Abstract.flip ε y = diagonal (sign ε) *ᵥ y := by
  funext a; simp [Graupel.Rejection.Abstract.flip, mulVec_diagonal]

theorem flip_inv (ε : ι → Bool) : MeasurePreserving (Graupel.Rejection.Abstract.flip ε) (gaussian ι) (gaussian ι) := by
  have := rot_inv (diagonal (sign ε)) (by
    rw [diagonal_transpose, diagonal_mul_diagonal]; simp [sgn_mul_self])
  convert this using 1
  funext y; exact flip_eq ε y

def mix (U : Matrix ι ι ℝ) (ε : ι → Bool) (y : ι → ℝ) : ι → ℝ := Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y

theorem mix_inv {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ε : ι → Bool) :
    MeasurePreserving (mix U ε) (gaussian ι) (gaussian ι) :=
  (rot_inv Uᵀ (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hU)).comp (flip_inv ε)

end Mldsa.LawG.S2
