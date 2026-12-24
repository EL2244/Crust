import Refine.GlazeLevers.Main
import Refine.GlazeLevers.Proof.Written
/-! # Marks reach the disk before a verdict shows: the theorems -/
namespace Refine.GlazeLevers.Marked
theorem written : Sign.Written := Sign.Marked.written Main.signed Main.pooled GlazeSamples.Main.stored
theorem shows : Sign.Shows := Sign.Marked.shows
end Refine.GlazeLevers.Marked
