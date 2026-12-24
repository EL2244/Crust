import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

noncomputable abbrev γ1 : Measure ℝ := gaussianReal 0 1

noncomputable def He (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)

noncomputable def h (k : ℕ) (x : ℝ) : ℝ := He k x / √(k ! : ℝ)

noncomputable def mehler (ρ y τ : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ * Real.exp (-(y - ρ * τ) ^ 2 / (2 * (1 - ρ ^ 2)) + y ^ 2 / 2)

end Mldsa.LawG
