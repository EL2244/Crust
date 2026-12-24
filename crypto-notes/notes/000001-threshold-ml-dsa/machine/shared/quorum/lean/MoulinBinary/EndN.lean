import MoulinBinary.End
import MoulinBinary.JoinHeard
/-! The end theorem on disputes, on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor
theorem heard : HeardOn (moulin JCode.entry) JCode.entry (reduceN (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => heard_on (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.On
