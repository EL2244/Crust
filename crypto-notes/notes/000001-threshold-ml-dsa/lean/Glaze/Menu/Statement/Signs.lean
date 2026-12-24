import Mathlib

/-!
# Signs under normal values

For a vector `g` of independent standard normal values the mean of
`exp(gᵀ M g)` is `det(1 - 2M)^(-1/2)`. The claim says that uniform signs give at most this number.

Not in Lean: the identity for normal values, which the claim does not need.
-/

noncomputable section

namespace Glaze.Menu

open Matrix

variable {n : ℕ}

/-- The vector of signs that the bits `b` name. -/
def signs (b : Fin n → Bool) : Fin n → ℝ := fun i => if b i then 1 else -1

/-- The mean of `exp(εᵀ M ε)` over the `2^n` vectors `ε` of signs. -/
def signMean (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ b : Fin n → Bool, Real.exp (signs b ⬝ᵥ M *ᵥ signs b)) / 2 ^ n

/-- `2M ≺ 1`: the form of `1 - 2M` is positive at each vector but zero. -/
def UnderHalf (M : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x : Fin n → ℝ, x ≠ 0 → 2 * (x ⬝ᵥ M *ᵥ x) < x ⬝ᵥ x

/-- **The bound.** Let `M` be symmetric with a diagonal that is not negative, and `2M ≺ 1`. Then `det(1 - 2M)` is positive,
and the mean over signs is at most `det(1 - 2M)^(-1/2)`. -/
def SignsClaim : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm → (∀ i, 0 ≤ M i i) → UnderHalf M →
    0 < (1 - (2 : ℝ) • M).det ∧ signMean M ≤ (1 - (2 : ℝ) • M).det ^ (-(1 / 2) : ℝ)

end Glaze.Menu

end
