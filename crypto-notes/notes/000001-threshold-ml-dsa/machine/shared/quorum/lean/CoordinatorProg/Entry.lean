import CoordinatorProg.PhaseEntry
import Coordinator.Stage
/-! The coordinator of a phase and the coordinator in a dispute. -/
namespace Threshold.JCode
def coordinator : Moulin.Out.Coordinator := ⟨phaseEntry .r_open, phaseEntry .r_take, phaseEntry .r_next, phaseEntry .r_call⟩
def claims : Lang.Proc := phaseEntry .r_claim
def disputeCoord : Moulin.Out.Coordinator := ⟨phaseEntry .h_open, phaseEntry .h_take, phaseEntry .h_next, phaseEntry .h_call⟩
end Threshold.JCode
