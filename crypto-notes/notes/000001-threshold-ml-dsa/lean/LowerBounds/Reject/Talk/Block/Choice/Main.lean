import LowerBounds.Reject.Talk.Block.Choice.Proof.Bound
/-! # Messages may pick the split of the nonce: the theorems -/
namespace LowerBounds.Reject.Talk.Block.Choice

/-- A block passes with chance at most the sum of its attempts' bounds. -/
theorem sumBound : SumBound := sumBound_holds

/-- A split that messages pick among `J` gains at most a factor `J` over the bound that all attempts meet. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- The sum holds if a public coin picks the menu of attempts. -/
theorem menu : Menu := menu_holds

/-- At ML-DSA-65's numbers such a block passes with chance at most `J / 66`, `J / 1,500` and `J / 60,000`. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

end LowerBounds.Reject.Talk.Block.Choice
