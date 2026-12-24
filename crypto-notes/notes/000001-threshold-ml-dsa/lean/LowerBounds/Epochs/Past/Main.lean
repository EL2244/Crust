import LowerBounds.Epochs.Past.Sharp
import LowerBounds.Epochs.Past.Orders
/-! # Moves that read earlier sets: the theorems -/
namespace LowerBounds.Epochs.Past

/-- The budget under moves that read earlier sets. -/
theorem past : ClaimPast := past_holds

/-- One set of signers in each epoch. -/
theorem fixed : ClaimFixed := fixed_holds

/-- The split under such moves, and exact sums. -/
theorem sharp : ClaimSharp := sharp_holds

/-- The bound with the mean square of the error. -/
theorem square : ClaimSquare := square_holds

/-- The bound for one profile with the mean square of the error. -/
theorem orders : ClaimOrders := orders_holds

end LowerBounds.Epochs.Past
