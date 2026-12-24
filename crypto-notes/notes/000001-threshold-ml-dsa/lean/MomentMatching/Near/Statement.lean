import MomentMatching.Statement
/-! # The floor for every rule

The claims `Floor` and `FloorSlope` ask that coefficients vanish exactly, which no stored table is known to do, and the second gives no
constant. The two claims here hold for every rule and every shift. What a rule leaves of its coefficients of orders 1 to
`2j - 2` enters as a factor `1 - (3^j/2) ε_j`, and the term of second order in the shift is written out. A claim says something
where this factor is positive. -/
noncomputable section
namespace MomentMatching
open MeasureTheory Finset

/-- `ε_j`, the length of the coefficients of orders 1 to `2j - 2`. -/
def miss (j : ℕ) (B : ℝ) (ψ : ℝ → ℝ) : ℝ := √(∑ k ∈ Icc 1 (2 * j - 2), Rhat B ψ k ^ 2)

/-- **The floor for every rule.** For each polynomial `q` of degree below `j`,
`(1 - (3^j/2) ε_j) E q(Z)² ≤ M E q(Z + B)²` with `M = 1/p`. -/
def NearFloor : Prop :=
  ∀ (j : ℕ) (B : ℝ) (ψ : Rule) (q : Polynomial ℝ), 0 < pr ψ.ψ → q.natDegree < j →
    (1 - 3 ^ j / 2 * miss j B ψ.ψ) * ∫ z, q.eval z ^ 2 ∂γ1 ≤ (∫ z, q.eval (z + B) ^ 2 ∂γ1) / pr ψ.ψ

/-- The constant `K = (e^(xB + B²/2) (1 + B²)^j - 1)/6` of the term of second order. -/
def bend (j : ℕ) (x B : ℝ) : ℝ := (Real.exp (x * B + B ^ 2 / 2) * (1 + B ^ 2) ^ j - 1) / 6

/-- **The slope for every rule.** For each root `x` of `He_j`, `(1 - (3^j/2) ε_j) e^(xB - K B²) ≤ M`. -/
def NearSlope : Prop :=
  ∀ (j : ℕ) (x B : ℝ) (ψ : Rule), He j x = 0 → 0 < pr ψ.ψ →
    (1 - 3 ^ j / 2 * miss j B ψ.ψ) * Real.exp (x * B - bend j x B * B ^ 2) ≤ 1 / pr ψ.ψ

end MomentMatching
