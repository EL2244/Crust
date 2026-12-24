import Mathlib

/-! The factor 2: noise independent of the run. -/
open MeasureTheory
namespace ExactLinearTest

/-- If for every bad run the event E follows with probability at least 1/2 over independent noise,
then Pr[Bad] ≤ 2 Pr[E]. -/
theorem doubling {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω)
    (ν : Measure Ω') [IsProbabilityMeasure ν] (Bad : Set Ω) (hB : MeasurableSet Bad)
    (E : Set (Ω × Ω')) (hE : MeasurableSet E) (h : ∀ ω ∈ Bad, 1 / 2 ≤ ν {x | (ω, x) ∈ E}) :
    μ Bad ≤ 2 * (μ.prod ν) E := by
  rw [Measure.prod_apply hE, ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator_one hB]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ Bad
  · rw [Set.indicator_of_mem hω]
    calc (1 : ENNReal) = 2 * (1 / 2) := by rw [one_div, ENNReal.mul_inv_cancel] <;> simp
      _ ≤ 2 * ν {x | (ω, x) ∈ E} := by gcongr; exact h ω hω
  · simp [Set.indicator_of_notMem hω]

example := doubling (Measure.dirac ()) (Measure.dirac ()) Set.univ .univ Set.univ .univ (by simp)

end ExactLinearTest
