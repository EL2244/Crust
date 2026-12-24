import LowerBounds.Reject.AnyLaw.Shares.Proof.Bound
import LowerBounds.Reject.AnyLaw.Shares.Proof.Counts
/-! # Key shares that depend on each other: the theorems -/
namespace LowerBounds.Reject.AnyLaw.Shares

/-- The bound for plain tests holds on dependent shares, with mixtures of translates of the envelopes. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- The parts bound the least eigenvalue from below. -/
theorem gapFromParts : GapFromParts := gapFromParts_holds

/-- At the reference widths a pass takes 52, 950 and 27,000 attempts at 9, 13 and 17 signers. -/
theorem attempts : Attempts := attempts_of lowerBound_holds

end LowerBounds.Reject.AnyLaw.Shares
