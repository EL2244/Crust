import LowerBounds.Reject.Checked.Proof.Numbers
/-! # Local nonces with checked inputs: the theorems -/
namespace LowerBounds.Reject.Checked

/-- The lower bound in closed form, for any parameters. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- At ML-DSA-65's numbers a pass takes 4, 7.5, 15 and 50,000 attempts at 9, 13, 17 and 67 parties. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

end LowerBounds.Reject.Checked
