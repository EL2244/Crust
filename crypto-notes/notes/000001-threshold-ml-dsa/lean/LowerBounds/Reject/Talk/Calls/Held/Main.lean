import LowerBounds.Reject.Talk.Calls.Held.Proof.Bound
/-! # Calls that hold key parts or pieces: the theorems -/
namespace LowerBounds.Reject.Talk.Held

/-- The formula `fit` gives the distribution of the terms given their sums. -/
theorem fits : Fits := fits_holds

/-- On a fixed graph, a set with no edge inside obeys the bound for any split, with its size in place of `T`. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- At ML-DSA-65's numbers a set of size 9, 10, 13 or 17 gives 66, 137, 1,500 or 60,000 attempts. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

end LowerBounds.Reject.Talk.Held
