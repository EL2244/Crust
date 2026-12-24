import Coordinator.CTop
import CoordinatorProg.DisputeCoordSits
import Moulin.Fits
/-! The end theorem on the coordinator in disputes. -/
namespace Threshold.Moulin.Out
noncomputable def reductionJ := reduceT tailJ evJ JCode.entry fits
/-- **Unless a session has no good party, a dispute names no honest party, and with more than 2f good ones a claim that was made has a finding.** -/
theorem judges : Judges JCode.entry JCode.disputeCoord reductionJ := refines.elim fun _ h => C.judges_of h.1 JPf.sits
end Threshold.Moulin.Out
