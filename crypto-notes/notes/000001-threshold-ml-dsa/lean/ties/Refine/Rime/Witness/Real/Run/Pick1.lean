import Refine.Rime.Witness.Twin.Best
import Refine.Rime.Witness.Twin.PickCheck
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel finds the offset and the pick of attempt 1 -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem best1 : (phasesOf try1.opened column0 column1).best 21372 = try1.shift := bestIs_spec (m := score1) (by decide +kernel)
theorem picks1 : picks column0 column1 sum mu try1 = true := by decide +kernel
end RimeReal.Values
