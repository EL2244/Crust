import LowerBounds.Leak.Open.Proof
/-! # The whole key from the messages of an open commitment: the theorems -/
namespace LowerBounds.Leak.Open

/-- The averaging bound on messages modulo `q`. -/
theorem key : Key := key_holds

/-- The counts at the sizes of ML-DSA-65. -/
theorem key65 : Key65 := key65_holds

end LowerBounds.Leak.Open
