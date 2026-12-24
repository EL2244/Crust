import CoordinatorProg.CoordinatorCode
import CoordinatorProg.DisputeCoordCode
import Lang.LinkDef
/-! The entries of the coordinator, and the program that is printed. -/
namespace Threshold.JCode
inductive PhaseEntry where | r_open | r_take | r_next | r_call | r_claim | h_open | h_take | h_next | h_call
  deriving DecidableEq
def phaseEntry : PhaseEntry → Lang.Proc
  | .r_open => r_open | .r_take => r_take | .r_next => r_next | .r_call => r_call | .r_claim => r_claim
  | .h_open => h_open | .h_take => h_take | .h_next => h_next | .h_call => h_call
def phaseEntries : List PhaseEntry := [.r_open, .r_take, .r_next, .r_call, .r_claim, .h_open, .h_take, .h_next, .h_call]
def shippedR : List Lang.Proc := phaseEntries.map fun e => (phaseEntry e).link
end Threshold.JCode
