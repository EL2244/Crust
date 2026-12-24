import LowerBounds.Reject.Talk.Block.Run.Proof.Bound
/-! # A run that stops at its first pass: the theorems -/
namespace LowerBounds.Reject.Talk.Block.Run

/-- A run passes within `m` attempts with chance at most `m (1 - T x) B + T x`. -/
theorem passesWithin : Within := within_holds

/-- Its mean length is at least `(1 - T x) / (2 B)`. -/
theorem meanLength : MeanLength := meanLength_holds

/-- At ML-DSA-65's numbers and 17 parties the mean length is at least 26,000. -/
theorem attempts17 : Attempts17 := attempts17_holds

end LowerBounds.Reject.Talk.Block.Run
