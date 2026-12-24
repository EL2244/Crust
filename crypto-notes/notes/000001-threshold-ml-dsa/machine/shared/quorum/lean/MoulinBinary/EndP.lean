import MoulinBinary.End
import MoulinBinary.JoinParted
/-! The end theorem on parts, on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor
theorem parted : PartedOn (moulin JCode.entry) JCode.entry (reduceP (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => parted_on (fun i => (carried i).1) h.1 tidy
end Threshold.Moulin.On
