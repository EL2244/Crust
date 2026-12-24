import LowerBounds.Reject.Dealt.Proof.Basic
/-! # Coins, dealt material and a partly joint nonce: the theorems -/
namespace LowerBounds.Reject.Dealt

/-- To sum two densities over a coordinate does not raise their squared Hellinger distance. -/
theorem errorMixes : ErrorMixes := errorMixes_holds

/-- Material that is independent of the states averages into the test: pass rates stay, and a key-free proof keeps its
error. -/
theorem averages : Averages := averages_holds

/-- The bound for free inputs holds when the test reads such material and a pass shows part of it. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- The bound for checked inputs holds as well. -/
theorem checkedBound : CheckedBound := checkedBound_holds

/-- The same averaging on the integers. -/
theorem Integers.averages : Integers.Averages := Integers.averages_holds

end LowerBounds.Reject.Dealt
