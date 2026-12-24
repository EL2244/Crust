import Steps.OutJoin
import MoulinBinary.OutEnd
/-! The end theorem on the coordinator. -/
namespace Threshold.Moulin.Free
open Lang Processor Out JCode On
/-- **Phases finish, failures have findings, and no honest party is named**, for all programs that follow the relation. -/
theorem viaCoordinator {U : Callee Bool Entry} {V : Callee Bool PhaseEntry} (hU : Plays (moulin JCode.entry) JCode.entry U) (hV : Plays (phaseCoord phaseEntry) phaseEntry V) :
    Out.Free.ViaCoordinator (moulin JCode.entry) JCode.entry (phaseCoord phaseEntry) phaseEntry U V coordinator JCode.claims disputeCoord On.reductionF On.reductionD On.reductionJ :=
  have r := refines_opened (room_eq ▸ JPf.refines)
  have l := laid_opened laid
  Out.Free.coordinator_on hU (fun i => (On.carried i).1) tidy hV (fun i => (On.coordinator_carried i).1) phaseEntry_tidy phaseEntry_all
    (finishes_of r l RPf.serves_keep holds holds2 signs) (F.finds_of r l RPf.serves_keep F.firsts F.found)
    (Y.copied_of r l RPf.serves_keep F.firsts holds holds2 signs F.found) (C.judges_of r JPf.sits)
end Threshold.Moulin.Free
