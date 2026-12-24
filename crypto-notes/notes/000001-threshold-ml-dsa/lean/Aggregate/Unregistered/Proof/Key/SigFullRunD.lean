import Aggregate.Unregistered.Proof.Key.SigFullIx

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

def floydSteps : List (ℕ × ℕ) := posSteps 0 49 ++ spSteps ++ signSteps 1 48 ++ [(162, 2 ^ 49 - 1)]

theorem floyd_run : run ix dm 7358 floydRows (done dm 7358 170 floydRows) floydSteps 0 0 = true := by decide +kernel

end Aggregate.Circuit.Unregistered.SigFull
