import LowerBounds.Reject.Lift.Main
/-! # An instance on a standard normal coordinate, and two controls -/
namespace LowerBounds.Reject.Lift
open MeasureTheory Set ProbabilityTheory

/-- On a standard normal coordinate, the test that passes when `Z > 0` meets every premise of `CutLifts` at `x = 0` and
`r = 1 / Pr[Z > 0]`, and the conclusion holds with equality. -/
theorem normal_cut_at_zero :
    Integrable id ((gaussianReal 0 1).restrict (Ioi 0)) ∧ 0 < (gaussianReal 0 1 (Ioi 0)).toReal ∧
    0 < (((gaussianReal 0 1).restrict (Ioi 0)) univ).toReal ∧
    (∫ z in Ioi 0, z ∂(gaussianReal 0 1)) / (gaussianReal 0 1 (Ioi 0)).toReal *
        (((gaussianReal 0 1).restrict (Ioi 0)) univ).toReal ≤ ∫ z, z ∂((gaussianReal 0 1).restrict (Ioi 0)) ∧
    CutsLiftAtMost (gaussianReal 0 1) ((gaussianReal 0 1).restrict (Ioi 0)) (gaussianReal 0 1 (Ioi 0)).toReal⁻¹ ∧
    1 = (gaussianReal 0 1 (Ioi 0)).toReal⁻¹ * (gaussianReal 0 1 (Ioi 0)).toReal := by
  have hx : 0 < (gaussianReal 0 1 (Ioi (0 : ℝ))).toReal := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h0
    simp at this
  have hμ : Integrable id (gaussianReal 0 1) := memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have t := cutIsTight (gaussianReal 0 1) 0 hx
  refine ⟨hμ.restrict, hx, ?_, t.2.ge, t.1, (inv_mul_cancel₀ hx.ne').symm⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hx

/-- A control: without a pass (`p = 0`) every other premise holds at `r = 0`, and the conclusion fails. -/
theorem control_needs_a_pass :
    CutsLiftAtMost (gaussianReal 0 1) 0 0 ∧ ¬ 1 ≤ (0 : ℝ) * (gaussianReal 0 1 (Ioi 0)).toReal := by
  refine ⟨fun θ => by simp, by simp⟩

/-- A control: a test that is independent of `Z` lifts no cut (`r = 1`), and the conclusion fails at
`x = 0`. So the premise on the mean carries the claim. -/
theorem control_needs_the_mean :
    CutsLiftAtMost (gaussianReal 0 1) ((1/2 : ENNReal) • gaussianReal 0 1) 1 ∧
    ¬ 1 ≤ (1 : ℝ) * (gaussianReal 0 1 (Ioi 0)).toReal := by
  constructor
  · intro θ
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, one_mul, ENNReal.toReal_mul]
    rfl
  · have hpos : 0 < (gaussianReal 0 1) (Iic (0:ℝ)) := by
      refine pos_iff_ne_zero.2 ?_
      intro h0
      have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h0
      simp at this
    have hc : (gaussianReal 0 1) (Ioi (0:ℝ)) = 1 - (gaussianReal 0 1) (Iic 0) := by
      rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    intro h
    rw [one_mul, hc] at h
    have hlt : 1 - (gaussianReal 0 1) (Iic (0:ℝ)) < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    simp at this
    linarith

end LowerBounds.Reject.Lift
