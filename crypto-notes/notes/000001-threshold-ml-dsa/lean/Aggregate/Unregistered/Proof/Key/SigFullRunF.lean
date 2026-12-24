import Aggregate.Unregistered.Proof.Key.SigFullIx

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

theorem count_run : run ix dm 7992 countRows (done dm 7992 37 countRows) countSteps 0 0 = true := by decide +kernel

end Aggregate.Circuit.Unregistered.SigFull
