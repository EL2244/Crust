import LowerBounds.Reject.Talk.Proof.Bound
import LowerBounds.Reject.Talk.Proof.Numbers
/-! # Talk does not lower the price of local tests: the theorems -/
namespace LowerBounds.Reject.Talk

/-- If two tuples of states and coins give one transcript, so does each mixture of them. -/
theorem rectangles : Rectangles := rectangles_holds

/-- A plain protocol with a key-free proof obeys the bound for local tests. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- With `J` challenges for one nonce the bound grows by a factor `J` at most, at the same error. -/
theorem manyChallenges : ManyChallenges := manyChallenges_holds

/-- With an opened commitment and the reference widths a pass takes 66, 1,500 and 60,000 attempts at 9, 13 and 17 parties. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attempts_of lowerBound_holds

end LowerBounds.Reject.Talk
