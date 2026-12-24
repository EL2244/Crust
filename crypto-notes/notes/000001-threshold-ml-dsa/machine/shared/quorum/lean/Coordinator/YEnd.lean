import Coordinator.YTop
import Coordinator.End
import Coordinator.FEnd
/-! The end theorem on phases with cloned stores. -/
namespace Threshold.Moulin.Out
/-- **Clones that are taken with their chains change nothing.** -/
theorem copied : Copied JCode.entry JCode.coordinator JCode.claims reductionF reductionD :=
  Y.copied_of (room_eq ▸ JPf.refines) laid RPf.serves_keep F.firsts holds holds2 signs F.found
end Threshold.Moulin.Out
