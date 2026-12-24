import Refine.Rime.Witness.Real.Twin
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel names the session and runs the accept tests -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem ssid_is : session gid mu sd1 sd2 (fun k => cond (Nat.beq k 0) cells0 (cond (Nat.beq k 1) cells1 cells2)) ssid = true := by decide +kernel
theorem accepts1 : now (coinsN key1 coin1) (accepts try0.ball piece1 nonce01) = true := by decide +kernel
theorem accepts2 : now (coinsN key2 coin2) (accepts try0.ball piece2 nonce02) = true := by decide +kernel
end RimeReal.Values
