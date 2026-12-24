import Mathlib

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Shared.MldsaGraupel.Rime

/-- True with chance `p`, cut at 1. -/
noncomputable def coin (p : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by
    simp [add_tsub_cancel_of_le (min_le_right p 1)])

end Shared.MldsaGraupel.Rime
