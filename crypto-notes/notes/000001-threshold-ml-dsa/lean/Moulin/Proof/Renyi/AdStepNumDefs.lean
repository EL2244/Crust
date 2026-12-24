import Mathlib

namespace Moulin.Proof.Renyi.Ad.StepP

noncomputable def Epsi (τ0 s1 : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * (s1 / (τ0 ^ 2 - s1 ^ 2 / 4)) * Real.exp (τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8)

noncomputable def EpsiSq (τ0 s1 : ℝ) : ℝ :=
  2 * (√(2 * Real.pi))⁻¹ * (s1 ^ 2 / (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2))) *
    Real.exp (3 * τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8)

noncomputable def Pt (z0 : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * (1 / z0) * Real.exp (-z0 ^ 2 / 2)

end Moulin.Proof.Renyi.Ad.StepP
