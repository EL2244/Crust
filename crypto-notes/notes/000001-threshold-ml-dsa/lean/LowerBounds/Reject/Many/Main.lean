import LowerBounds.Reject.Many.Proof.Basic
import LowerBounds.Reject.Many.Proof.Chain
/-! # When one nonce meets many challenges: the theorems -/
namespace LowerBounds.Reject.Many

/-- Under exact key-free simulation, a test that chooses one of K challenges passes at most as often as the sum over
the challenges of the bounds of LocalIsBest. -/
theorem manyExact : ManyExact := manyExact_holds

/-- Under exact key-free simulation, with key parts of sizes η_j that can be 0, boxes whose passes verify gain nothing from further challenges. -/
theorem boxManyExact : BoxManyExact := boxManyExact_holds

/-- The L1 error of the passes with one challenge is at most the L1 error over choice and response. -/
theorem l1Restricts : L1Restricts := l1Restricts_holds

/-- With free inputs and K challenges, p is at most K times the product of ρ_j / (1 - λ_j K ε). -/
theorem manyFreeInputs : ManyFreeInputs := manyFreeInputs_holds

/-- With the error counted against the honest rate, the game of some challenge passes at rate p/K or more and is
key-free within K ε. -/
theorem oneOfMany : OneOfMany := oneOfMany_holds

end LowerBounds.Reject.Many
