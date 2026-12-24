import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma σb_eq (β : ℝ) : Real.exp (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * β / 2) = Real.exp β := by
  congr 1; push_cast; ring

end Mldsa.LawG.Ad.XL
