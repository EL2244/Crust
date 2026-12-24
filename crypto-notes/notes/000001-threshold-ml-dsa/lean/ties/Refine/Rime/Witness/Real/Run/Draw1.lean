import Refine.Rime.Witness.Twin.DrawNonce
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel draws the nonces of attempt 1 -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem nonce11_drawn : nonceIs key1 label11 nonce11 = true := by decide +kernel
theorem nonce12_drawn : nonceIs key2 label12 nonce12 = true := by decide +kernel
end RimeReal.Values
