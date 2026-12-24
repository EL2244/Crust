import Mathlib

open Finset

namespace Mldsa.LawG.Lb.LStepP

noncomputable def Ct (θ s : ℝ) : ℝ := Real.exp (θ * (θ - 1) * s / 2)

noncomputable def P2u (θ t ρ2 qb : ℝ) : ℝ := 2 / t ^ 2 *
  (Real.exp (((θ + t) ^ 2 - θ ^ 2) * qb / 2 + (θ + t) ^ 2 * qb / 2) +
    Real.exp (t * (θ * (1 - ρ2) * qb) + max ((θ - t) ^ 2 - θ ^ 2) 0 * qb / 2 + (θ - t) ^ 2 * qb / 2))

end Mldsa.LawG.Lb.LStepP
