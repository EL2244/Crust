import LowerBounds.Reject.Talk.Block.Proof.Bound
/-! # A block of attempts with talk across them: the theorem -/
namespace LowerBounds.Reject.Talk.Block

/-- A block of `J` attempts, of which one is released, passes with chance at most `J` times the bound for one attempt. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- At ML-DSA-65's numbers a block passes with chance at most `J / 66`, `J / 1,500` and `J / 60,000`. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

end LowerBounds.Reject.Talk.Block
