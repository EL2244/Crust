import MoulinMajority.Counted.Proof.Programs.AlgVals
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (weightAt)
variable {E : Library} {v w : Val}

instance : Ev E v (1 : Moulin.Fp) fp (.num 1) 2 := oneP
end MoulinMajority.Counted.Programs
