import Aggregate.Unregistered.Proof.Key.SigFullIx

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

theorem th_run : run ix dm 7218 (step2 sLF) (done dm 7218 21 (step2 sLF)) thSteps 0 0 = true := by decide +kernel
theorem bf_run : run ix dm 7239 (step3 sLF) (done dm 7239 119 (step3 sLF)) (single (step3 sLF)) 0 0 = true := by decide +kernel

end Aggregate.Circuit.Unregistered.SigFull
