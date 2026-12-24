import MoulinBinary.End
import MoulinBinary.JoinClockQ
/-! The end theorem on machine code for the game with a clock and superposition queries. -/
namespace Threshold.Moulin.On
open Lang Processor
theorem secureTQ : SecureOnTQ (moulin JCode.entry) JCode.entry (reduceTQ (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_onTQ (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.On
