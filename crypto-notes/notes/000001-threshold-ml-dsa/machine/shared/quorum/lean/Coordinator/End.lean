import Coordinator.JFin
import Coordinator.JLaidP
import Coordinator.JFour
import Coordinator.DMain
import Coordinator.DMain2
import CoordinatorProg.Serve
import Moulin.Fits
/-! The end theorem on phases with false holders. -/
namespace Threshold.Moulin.Out
noncomputable def reductionF := reduceF JCode.entry fits
/-- **A phase ends with the outcome of the tests, and no honest holder is named.** -/
theorem finishes : Finishes JCode.entry JCode.coordinator reductionF :=
  RPf.serves.elim fun _ h => finishes_of (room_eq ▸ JPf.refines) laid h holds holds2 signs
end Threshold.Moulin.Out
