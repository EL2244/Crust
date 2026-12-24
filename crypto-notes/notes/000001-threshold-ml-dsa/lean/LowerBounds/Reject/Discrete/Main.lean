import LowerBounds.Reject.Discrete.Proof.StockNumbers
/-! # Local nonces on the integers: the theorems

All of them limit key-free proofs under free inputs. -/
namespace LowerBounds.Reject.Discrete

/-- The lower bound in closed form for discrete Gaussian key parts and pieces. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- With an opened commitment, the reference widths, an error of `2^-64` and discrete Gaussian key parts that are hard by an
estimate, a pass takes 44, 740 and 20,000 attempts at 9, 13 and 17 parties. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

/-- The lower bound in closed form for key parts that tilt well. -/
theorem tiltBound : TiltBound := tiltBound_holds

/-- A uniform value on `[-4, 4]` tilts well. -/
theorem stockTilt : StockTilt := stockTilt_holds

/-- With an opened commitment, the reference width on `s₂`, an error of `2^-64` and key parts uniform on `[-4, 4]`, a pass takes
40, 580 and 12,000 attempts at 9, 13 and 17 parties. -/
theorem attemptsStockKeys : AttemptsStockKeys := attemptsStockKeys_holds

end LowerBounds.Reject.Discrete
