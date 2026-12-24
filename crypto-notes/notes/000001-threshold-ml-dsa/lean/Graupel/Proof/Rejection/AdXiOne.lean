import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.XiP

lemma cosh_le_of {x y ch : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h : Real.cosh y ≤ ch) : Real.cosh x ≤ ch :=
  (Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy)).trans h

lemma sqrt_mono_k {a b : ℝ} (k : ℕ) (h : a ≤ b) : √(a * k) ≤ √(b * k) :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k))

end Mldsa.LawG.Ad.XiP
