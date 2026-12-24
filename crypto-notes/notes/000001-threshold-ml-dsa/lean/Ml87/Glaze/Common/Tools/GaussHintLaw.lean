import Ml87.Glaze.Common.Tools.GaussBand
-- A copy of `Common.Tools.GaussHintLaw`, cut to what is used here, with no constant changed.
/-! # Rounding and fraction of a real vector are measurable -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss.OneHint

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `round e` at each coordinate. -/
noncomputable def rnd (e : ι → ℝ) : ι → ℤ := fun i => round (e i)

/-- The fraction `e - round e`. -/
noncomputable def frac (e : ι → ℝ) : ι → ℝ := fun i => e i - round (e i)

lemma measurable_rnd : Measurable (rnd (ι := ι)) := by
  unfold rnd
  refine Measurable.of_eval fun i => ?_
  simp only [round_eq]
  exact Int.measurable_floor.comp (by fun_prop)

lemma measurable_frac : Measurable (frac (ι := ι)) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_pi_apply i).sub
    ((measurable_of_countable fun n : ℤ => (n : ℝ)).comp ((measurable_pi_apply i).comp measurable_rnd))

end Common.Gauss.OneHint
