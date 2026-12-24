import Refine.Rime.Witness.Twin.PickCheck
import Refine.Ogive.Witness.Worked.Values
/-! # The kernel finds the pick of the first attempt -/
namespace Refine.Ogive.Witness.Worked
open RimeTwin
set_option maxRecDepth 100000

theorem picks0 : picks dealt.column0 dealt.column1 dealt.sum dealt.mu try0 = true := by decide +kernel
end Refine.Ogive.Witness.Worked
