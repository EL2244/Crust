import MoulinBinary.End
import MoulinBinary.JoinLocked
/-! The end theorem on encrypted shares of the response, on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor
theorem locked : LockedOn (moulin JCode.entry) JCode.entry (reduceL (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => locked_on (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.On
