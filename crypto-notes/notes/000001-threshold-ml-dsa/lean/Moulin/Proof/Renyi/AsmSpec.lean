import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi

noncomputable def Dsh (τ μ η : ℝ) : ℝ := (1 + (2 * τ + μ) / (1 - τ)) * (1 + η) - 1

end Moulin.Proof.Renyi
