import Coordinator.STop
import Coordinator.SBytes
import Coordinator.FEnd
import Coordinator.CEnd
/-! The end theorem on a phase with a dispute. -/
namespace Threshold.Moulin.Out
noncomputable def reductionE := reduceG S.tailS S.finS JCode.entry fits
/-- **The dispute on a claim of a phase names no honest party, and with more than 2f good ones it leaves none out as late.** -/
theorem settles : Settles JCode.entry JCode.coordinator JCode.disputeCoord JCode.claims reductionE :=
  S.settles_of (room_eq ▸ JPf.refines) laid RPf.serves_keep F.firsts F.found S.bytewise JPf.sits
end Threshold.Moulin.Out
