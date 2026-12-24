import Refine.Ogive.Witness.Narrow
import Refine.Ogive.Witness.Worked.Values
/-! # The kernel finds the offset at hid = 20,000 -/
namespace Refine.Ogive.Witness.Narrow
open RimeTwin Worked
set_option maxRecDepth 100000

theorem best : (phasesOf try0.opened dealt.column0 dealt.column1).best 20000 = 3387 := bestIs_spec (m := 85326) (by decide +kernel)
end Refine.Ogive.Witness.Narrow
