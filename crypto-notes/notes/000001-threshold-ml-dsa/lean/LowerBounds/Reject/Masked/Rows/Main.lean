import LowerBounds.Reject.Masked.Rows.Proof.Any
import LowerBounds.Reject.Masked.Rows.Proof.Best
import LowerBounds.Reject.Masked.Rows.Proof.Pick
/-! # Joint tests under masks, for smaller groups and many challenges: the theorems -/
namespace LowerBounds.Reject.Masked.Rows

/-- On any sharing, some set takes at least 1.6, 3.6 and 13 attempts at 3 of 5, 7 of 10 and 13 of 19. -/
theorem anyRows : AnyRows := anyRows_holds

/-- On the best sharing every set takes at least 1.6, 3.9, 16 and 44 at these sizes and at 17 of 25. -/
theorem bestRows : BestRows := bestRows_holds

/-- A pick among `I` challenges gives a model with one challenge, the same error and `1 / I` of the passes. -/
theorem pick : Pick := pick_holds

/-- At 17 of 25 a pick among `I` challenges passes with chance at most `I / 27` at some set, and `I / 43` on the best sharing. -/
theorem pickCounts : PickCounts := pickCounts_holds

end LowerBounds.Reject.Masked.Rows
