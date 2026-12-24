import LowerBounds.Reject.Masked.Sharp.Statement
import LowerBounds.Reject.Masked.Proof.All
/-! # A joint test under masks, with smaller losses: the theorem -/
namespace LowerBounds.Reject.Masked.Sharp

/-- The bound of a chain holds with an error of the later levels and a loss in the exponent that are no larger. -/
theorem lowerBound : LowerBound := sharp_holds

end LowerBounds.Reject.Masked.Sharp
