import Honest.CFewK
import Honest.CFewP
import Honest.CKey
import Honest.CWrap
namespace Threshold.Moulin.Hon
/-- **The chances of the rare events.** -/
theorem chances : Chances := ⟨fewK_le, fewP_le, key_le, wraps_on, wraps_le, masks_le, meet_le⟩
end Threshold.Moulin.Hon
