import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.Inter

lemma qpow {q d : ℝ} (hq : 0 < q) {a : ℕ} (ha : 1 ≤ a) : q * (d / q) ^ a = d ^ a / q ^ (a - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [div_pow, Nat.add_sub_cancel]
  field_simp
  ring

end Mldsa.LawG.Ad.Inter
