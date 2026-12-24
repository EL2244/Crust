import Refine.Rime.Witness.Real.Twin
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel makes the two identity keys -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem pid_is : named xi1 xi2 head pid = true := by decide +kernel
end RimeReal.Values
