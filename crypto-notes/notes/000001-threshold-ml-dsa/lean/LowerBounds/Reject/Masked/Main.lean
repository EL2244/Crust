import LowerBounds.Reject.Masked.Proof.All
/-! # A joint test under masks still pays for the sharing: the theorems -/
namespace LowerBounds.Reject.Masked

/-- A chain of coalitions bounds the chance of a pass, with the chain value in the exponent. -/
theorem lowerBound : LowerBound := lowerBound_of sharp_holds

/-- The coalitions that miss one signer each bound it alone, with smaller losses. -/
theorem firstLevel : FirstLevel := firstLevel_holds

/-- Each chain has its shifts, and they are unique. -/
theorem shiftExists : ShiftExists := shiftExists_holds

/-- The chain value is at most the mean squared length of the parts of any sharing with these directions. -/
theorem underFactor : UnderFactor := underFactor_holds

end LowerBounds.Reject.Masked
