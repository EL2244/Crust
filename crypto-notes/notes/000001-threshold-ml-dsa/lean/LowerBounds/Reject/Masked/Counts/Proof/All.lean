import LowerBounds.Reject.Masked.Counts.Proof.Join
import LowerBounds.Reject.Masked.Counts.Proof.Raise
import LowerBounds.Reject.Masked.Counts.Proof.Place
import LowerBounds.Reject.Masked.Counts.Proof.Best
import LowerBounds.Reject.Masked.Counts.Proof.Cells
/-! # The counts, from the bounds in closed form -/
namespace LowerBounds.Reject.Masked.Counts

theorem anySharing_of (h1 : Sharp) (h2 : FirstLevel) (h3 : ShiftExists) : AnySharing :=
  anySharing_of_steps h3 (placement_of dualBound_holds) (raise_of h3) (lateCount_of h1) (headCount_of h2)

theorem bestSharing_of (h2 : FirstLevel) (h3 : ShiftExists) : BestSharing :=
  bestSharing_of_steps bestGram_holds (evenCount_of h2 h3)

end LowerBounds.Reject.Masked.Counts
