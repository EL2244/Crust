import Shared.Gauss.Lemmas.RimeDefsGraupel
open Shared.MldsaGraupel.Rime

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Mldsa.Rime

set_option linter.unusedSectionVars false

theorem coin_true (p : ℝ≥0∞) : coin p true = min p 1 := rfl
theorem coin_false (p : ℝ≥0∞) : coin p false = 1 - min p 1 := rfl

end Mldsa.Rime
