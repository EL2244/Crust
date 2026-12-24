import LowerBounds.Reject.Lift.Proof.Basic
/-! # A cut on one coordinate lifts the pass rate: the theorems -/
namespace LowerBounds.Reject.Lift

/-- If no cut `Z > θ` lifts the pass chance more than `r` times, then `E[Z; pass] ≤ Pr[pass] (q + r E[(Z - q)⁺])`
for every `q`. -/
theorem tailMean : TailMean := tailMean_holds

/-- If the mean of `Z` on a pass reaches its mean above `x`, no factor below `1 / Pr[Z > x]` bounds the lift of all cuts. -/
theorem cutLifts : CutLifts := cutLifts_holds

/-- The same for a standard normal `Z`. -/
theorem gaussianCutLifts : GaussianCutLifts := gaussianCutLifts_holds

/-- The test that passes exactly when `Z > x` reaches the bound. -/
theorem cutIsTight : CutIsTight := cutIsTight_holds

end LowerBounds.Reject.Lift
