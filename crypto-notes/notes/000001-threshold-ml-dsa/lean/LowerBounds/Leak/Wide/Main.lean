import LowerBounds.Leak.Wide.Proof
/-! # The counts for keys of any size: the theorems -/
namespace LowerBounds.Leak.Wide

/-- The count for any nonces, by the size of `s₁`. -/
theorem anyNonce65 : AnyNonce65 := anyNonce65_holds

/-- The count for an open commitment, by the size of the missed part of `s₂`. -/
theorem key65 : Key65 := key65_holds

end LowerBounds.Leak.Wide
