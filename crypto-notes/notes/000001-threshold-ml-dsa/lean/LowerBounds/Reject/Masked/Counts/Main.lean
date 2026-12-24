import LowerBounds.Reject.Masked.Counts.Proof.All
import LowerBounds.Reject.Masked.Proof.All
/-! # Joint tests under masks at 17 of 25: the theorems -/
namespace LowerBounds.Reject.Masked.Counts

/-- On any sharing, some set of 17 among 25 takes at least 27 attempts for a pass. -/
theorem anySharing : AnySharing := anySharing_of sharp_holds firstLevel_holds shiftExists_holds

/-- On the sharing of least factor, every set takes at least 43. -/
theorem bestSharing : BestSharing := bestSharing_of firstLevel_holds shiftExists_holds

end LowerBounds.Reject.Masked.Counts
