import MoulinCores.Statement.Test
import Common.Smoothing.Statement

/-! # Serac: the moment of Lemma 4 under a real normal noise

`TableBounds` bounds `Ξ_α` for noise on the integers, the form that the proof of the theorem reads. Here it is bounded in the form that
section 4 of proofs/serac.md prints, for a normal noise of variance `V_s` on `ℝ^1280`. -/
noncomputable section
namespace MoulinCores
open Common Finset MeasureTheory
open scoped ENNReal
variable (k : ℕ) (ν : Vec 5 ℤ)

/-- `φ_{V_s}(z - Δ x)`. -/
def normalAt (x : Vec 5 ℤ) (z : Vec 5 ℝ) : ℝ≥0∞ := .ofReal (∏ i, Smoothing.density √(smoothing k) (z i - stepSize k * x i))
/-- The density of `𝒬'`, the table on its grid plus the noise. -/
def plainDensity (z : Vec 5 ℝ) : ℝ≥0∞ := mean table fun x => normalAt k x z
/-- `ℓ(z)`: the density of the table that is tilted by `exp θ` and shifted by `ν`, over that of `𝒬'`. -/
def densityRatio (z : Vec 5 ℝ) : ℝ≥0∞ :=
  (mean table fun x => .ofReal (Real.exp (logRatio k ν x)) * normalAt k x fun i => z i - ν i) / plainDensity k z

/-- **Lemma 4, second bound, as printed.** `𝒬'` has total mass one, the integrand is measurable, and
`Ξ_α = E ℓ^α - 1 - α (N - 1) ≤ α² 2^-81.5` for the orders 2 to 1,024. -/
def NormalNoise : Prop := ∀ (k : ℕ) (ν : Vec 5 ℤ) (α : ℝ), Scale k → ShortShift ν → 2 ≤ α → α ≤ 1024 →
  ∫⁻ z, plainDensity k z = 1 ∧ Measurable (fun z => plainDensity k z * densityRatio k ν z ^ α) ∧
  ∫⁻ z, plainDensity k z * densityRatio k ν z ^ α ≤ .ofReal (1 + α * (tiltTotal k ν - 1) + α ^ 2 * bits 81.5)

end MoulinCores
