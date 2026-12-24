import Refine.Rime.Witness.Twin.Best
import Refine.Rime.Witness.Twin.PickCheck
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel finds the offset and the pick of attempt 2 -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem best2 : (phasesOf try2.opened column0 column1).best 21372 = try2.shift := bestIs_spec (m := score2) (by decide +kernel)
theorem picks2 : picks column0 column1 sum mu try2 = true := by decide +kernel
end RimeReal.Values
