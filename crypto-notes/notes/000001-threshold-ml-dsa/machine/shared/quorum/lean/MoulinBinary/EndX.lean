import MoulinBinary.End
import MoulinBinary.JoinClock
import MoulinBinary.JoinHidden
/-! The end theorems on machine code for the game with a clock and for shares. -/
namespace Threshold.Moulin.On
open Lang Processor
theorem secureT : SecureOnT (moulin JCode.entry) JCode.entry (reduceT (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_onT (fun i => (carried i).1) h.1 tidy
theorem hidden : HiddenOn (moulin JCode.entry) JCode.entry (reduceH (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => hidden_on (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.On
