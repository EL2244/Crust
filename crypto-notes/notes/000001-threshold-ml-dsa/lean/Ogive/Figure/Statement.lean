import Ogive.Statement.Rows
/-! # Theorem 1 as one figure, for the win on approvals -/
noncomputable section
namespace Ogive.Three
open Common

/-- **One figure.** Take one of the rows 1 to 12 with its samplers, at most 2^70 attempts, 2^128 calls of oracles and 2^100 moves, and a level x of 2^-204 or more for
the sum of the two advantages. A forgery on a message with fewer than T corrupt or approving parties has a chance of at most 2^-124 + 5 x. By hand, for T of 2 or more a search among the 2^225.3 challenges in 2^128 calls wins with a chance near 2^-98, so for such a forger x is above 2^-101. -/
def Figure : Prop := ∀ r ∈ rows, ∀ Γ : Setting, Γ.At r.ρ → Γ.Qa ≤ 2 ^ 70 → ∀ 𝒜 : Adversary Γ, Counted 𝒜 (2 ^ 128) (2 ^ 100) →
  ∀ x : ℝ, 1 / 2 ^ 204 ≤ x → keyTerm (front 𝒜) + targetTerm (front 𝒜) ≤ x → (game Unapproved).chance 𝒜 ≤ 1 / 2 ^ 124 + 5 * x
end Ogive.Three
