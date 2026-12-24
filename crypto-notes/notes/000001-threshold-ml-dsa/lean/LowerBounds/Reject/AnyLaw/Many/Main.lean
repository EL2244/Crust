import LowerBounds.Reject.AnyLaw.Many.Proof.Mix
/-! # Many challenges for one nonce, for pieces of any density: the theorems -/
namespace LowerBounds.Reject.AnyLaw.Many

/-- The bound for plain tests holds for the sums over the challenges, at the same error. -/
theorem plainTests : PlainTests := plainTests_holds

/-- With J challenges an attempt passes with chance at most J/61, J/1,280 and J/44,000 at 9, 13 and 17 parties. -/
theorem attempts : Attempts := attempts_holds

end LowerBounds.Reject.AnyLaw.Many
