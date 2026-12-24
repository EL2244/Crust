import Aggregate.Unregistered.Proof.Key.SigFullIx

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

theorem dec_run : run ix dm 7528 decodeList (done dm 7528 464 decodeList) decSteps 0 0 = true := by decide +kernel

end Aggregate.Circuit.Unregistered.SigFull
