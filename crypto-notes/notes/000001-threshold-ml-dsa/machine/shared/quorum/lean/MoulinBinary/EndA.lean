import MoulinBinary.End
import MoulinBinary.JoinAligned
/-! The end theorem on shares in phases, on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor
theorem aligned : AlignedOn (moulin JCode.entry) JCode.entry (reduceA (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => aligned_on (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.On
