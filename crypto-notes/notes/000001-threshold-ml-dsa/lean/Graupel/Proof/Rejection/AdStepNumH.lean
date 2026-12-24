import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.StepP

namespace NumC

lemma exp_le5 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 5) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, abs_of_nonneg h0] at h
  norm_num at h
  have := (abs_le.1 h).2
  nlinarith [pow_nonneg h0 5]

end NumC

end Mldsa.LawG.Ad.StepP
