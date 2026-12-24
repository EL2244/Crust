import Refine.Rime.Witness.Real.Twin
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel signs the certification of party 2 -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem certifies2 : certifies xi2 (ascii "rime/keygen/certify") certified2 (.replicate 32 rnd2) = true := by decide +kernel
end RimeReal.Values
