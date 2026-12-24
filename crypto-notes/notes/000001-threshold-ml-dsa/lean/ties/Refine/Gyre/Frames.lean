import Refine.Gyre.Proof.Handle
/-! # The counter of the walk over frames never ends it early -/
namespace Refine.Gyre
open Common
open _root_.Gyre

/-- All counters of at least the delivery's length give the same walk. -/
theorem framesCounter [gyre.Ext] (O : Party.Oracles) (me : Option Party.Identity) (n m : ℕ) (y : Party.Member)
    (last : Except Party.Abort Bytes) (b : Bytes) (hn : b.length ≤ n) (hm : b.length ≤ m) :
    y.frames O H E Ends me n last b = y.frames O H E Ends me m last b := frames_fuel O me n m y last b hn hm
end Refine.Gyre
