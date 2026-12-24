import Refine.GlazeLasting.Main
import Refine.GlazeLasting.Proof.Written
/-! # Marks reach the disk before a verdict shows: the theorems -/
namespace Refine.GlazeLasting.Marked
theorem written : Sign.Written := Sign.Marked.written Main.signed Main.pooled Main.stored
theorem shows : Sign.Shows := Sign.Marked.shows
end Refine.GlazeLasting.Marked
