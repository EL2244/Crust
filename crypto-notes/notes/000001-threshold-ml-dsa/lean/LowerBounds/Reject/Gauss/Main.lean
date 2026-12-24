import LowerBounds.Reject.Gauss.Proof.Curve
import LowerBounds.Reject.Gauss.Proof.Local
import LowerBounds.Reject.Gauss.Proof.Orders
/-! # Local nonces in the Gaussian model: the theorems -/
namespace LowerBounds.Reject.Gauss

/-- The lower bound in closed form, for any parameters. -/
theorem lowerBound : LowerBound := lowerBound_holds

/-- At an error of `2^-64` a pass takes `exp(7.37 T^1.5 b₀)` attempts, for `0.02 ≤ b₀ √T ≤ 0.26`. -/
theorem oneConstant : OneConstant := oneConstant_holds

/-- The same constant for any widths, with `b₀` the shortest shift of a hard pair. -/
theorem anyWidths : AnyWidths := anyWidths_holds

/-- With an opened commitment and the reference widths a pass takes 66, 1,500 and 60,000 attempts at 9, 13 and 17 parties. -/
theorem attemptsMldsa65 : AttemptsMldsa65 := attemptsMldsa65_holds

/-- Local tests obey nearly the same bound when the proof covers honest play alone. -/
theorem localTests : LocalTests := localTests_holds

/-- For local tests the same three counts hold when the proof covers honest play alone. -/
theorem attemptsLocal : AttemptsLocal := attemptsLocal_holds

/-- Point by point, the Hellinger error lies below the integrands of the `L¹` distance, of relative entropy and of the
Hellinger divergence of each order from 1/2 on. The step to Rényi divergences is Lemma 8 (1) of `proofs/lower-bounds/reject-counts.md`. -/
theorem errorOrders : ErrorOrders := errorOrders_holds

end LowerBounds.Reject.Gauss
