import Mathlib

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace Mldsa.MoulinTracked.Inst
open Mldsa.MoulinTracked

abbrev Pm : ℕ := 240 * 8380417 * 2 ^ 13 + 1
instance : NeZero Pm := ⟨by norm_num⟩

end Mldsa.MoulinTracked.Inst
