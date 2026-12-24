import LowerBounds.CheckedVotes.Proof.Theorem
import LowerBounds.CheckedVotes.Proof.Linear
import LowerBounds.CheckedVotes.Witness.Controls
/-! # A checked vote is a VUF: the top theorems -/
namespace LowerBounds.CheckedVotes

/-- Theorem 1: a predictor of one party's contribution breaks the hiding of the seed, and uniqueness is pinning restated. -/
theorem vuf : Claim := claim

/-- Lemma 2: a linear opening with unit weights pins each contribution, unless its hash collides. -/
theorem linear_pins : ClaimLinear := linear

/-- Lemma 2 as a union bound on one run. -/
theorem linear_pins_chance : ClaimLinearChance := linear_chance

/-- Lemma 2 against a breaker of pins. -/
theorem linear_pins_join : ClaimJoin := join

/-- A linear opening factors through its contributions. -/
theorem linear_opening_factors : ClaimLinearFactors := linear_factors

end LowerBounds.CheckedVotes
