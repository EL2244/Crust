import Aggregate.Unregistered.Proof.Key.SigFullIx
import Aggregate.Unregistered.Statement.Key.SigDefs

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

theorem glue_run : run ix dm 1024 glueRows (done dm 1024 97 glueRows) glueSteps 0 0 = true := by decide +kernel
theorem tsel_run : run ix dm 6521 tselRows (done dm 6521 25 tselRows) (single tselRows) 0 0 = true := by decide +kernel
theorem xmu_run : run ix dm 7146 xmuRows (done dm 7146 8 xmuRows) (single xmuRows) 0 0 = true := by decide +kernel
theorem units_in : (pair0 ++ pair2 ++ u3).zipIdx.all (fun x => inputKnown ix dm (1121 + 600 * x.2) x.1) = true := by
  decide +kernel
theorem u1_in : inputKnown ix dm 6546 (u1 []) = true := by decide +kernel

end Aggregate.Circuit.Unregistered.SigFull
