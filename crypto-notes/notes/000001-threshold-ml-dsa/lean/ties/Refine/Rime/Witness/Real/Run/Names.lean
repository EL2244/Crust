import Refine.Rime.Witness.Real.Twin
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel runs the short hashes -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem xi1_is : gives 32 "rime/keygen/identity" [(seed 0).bytes] xi1 = true := by decide +kernel
theorem key1_is : gives 32 "rime/masked-65/root/key" [(root 0).bytes] key1 = true := by decide +kernel
theorem own1_is : starts key1 1 1048832 idLabel 64 own1 = true := by decide +kernel
theorem pieceKey1_is : gives 32 "rime/masked-65/piece/key" [(sown 0).bytes, sid.bytes, le16 2] pieceKey1 = true := by decide +kernel
theorem pieceLabel1_is : gives 64 "rime/masked-65/piece" [sid.bytes, le16 2, [0]] pieceLabel1 = true := by decide +kernel
theorem mac1_is : gives 64 "rime/keygen/mac" [(seed 0).bytes, gid, le16 1, flat (secret 0)] mac1 = true := by decide +kernel
theorem boxed1_is : hash (frame "rime/keygen/box" [(seed 0).bytes, mac1]) 128
    (fun x => decide (Rime.xorBytes (flat (secret 0)) x = boxed1)) = true := by decide +kernel
theorem certified1_is : gives 64 "rime/keygen/certify" [gid, le16 1, boxed1 ++ mac1] certified1 = true := by decide +kernel
theorem token1_is : gives 64 "rime/masked-65/token" [gid, le16 1, handle, .replicate 32 0] token1 = true := by decide +kernel
theorem sd1_is : starts key1 4 2 token1 48 sd1 = true := by decide +kernel
theorem coin1_is : gives 64 "rime/masked-65/coin" [token1, lb, le16 0] coin1 = true := by decide +kernel
theorem label01_is : gives 64 "rime/masked-65/nonce" [token1, le16 0] label01 = true := by decide +kernel
theorem label11_is : gives 64 "rime/masked-65/nonce" [token1, le16 1] label11 = true := by decide +kernel
theorem label21_is : gives 64 "rime/masked-65/nonce" [token1, le16 2] label21 = true := by decide +kernel
theorem xi2_is : gives 32 "rime/keygen/identity" [(seed 1).bytes] xi2 = true := by decide +kernel
theorem key2_is : gives 32 "rime/masked-65/root/key" [(root 1).bytes] key2 = true := by decide +kernel
theorem own2_is : starts key2 1 2097664 idLabel 64 own2 = true := by decide +kernel
theorem pieceKey2_is : gives 32 "rime/masked-65/piece/key" [(sown 1).bytes, sid.bytes, le16 1] pieceKey2 = true := by decide +kernel
theorem pieceLabel2_is : gives 64 "rime/masked-65/piece" [sid.bytes, le16 1, [0]] pieceLabel2 = true := by decide +kernel
theorem mac2_is : gives 64 "rime/keygen/mac" [(seed 1).bytes, gid, le16 2, flat (secret 1)] mac2 = true := by decide +kernel
theorem boxed2_is : hash (frame "rime/keygen/box" [(seed 1).bytes, mac2]) 128
    (fun x => decide (Rime.xorBytes (flat (secret 1)) x = boxed2)) = true := by decide +kernel
theorem certified2_is : gives 64 "rime/keygen/certify" [gid, le16 2, boxed2 ++ mac2] certified2 = true := by decide +kernel
theorem token2_is : gives 64 "rime/masked-65/token" [gid, le16 2, handle, .replicate 32 0] token2 = true := by decide +kernel
theorem sd2_is : starts key2 4 2 token2 48 sd2 = true := by decide +kernel
theorem coin2_is : gives 64 "rime/masked-65/coin" [token2, lb, le16 0] coin2 = true := by decide +kernel
theorem label02_is : gives 64 "rime/masked-65/nonce" [token2, le16 0] label02 = true := by decide +kernel
theorem label12_is : gives 64 "rime/masked-65/nonce" [token2, le16 1] label12 = true := by decide +kernel
theorem label22_is : gives 64 "rime/masked-65/nonce" [token2, le16 2] label22 = true := by decide +kernel
theorem idLabel_is : gives 64 "rime/masked-65/id" [sid.bytes] idLabel = true := by decide +kernel
theorem shared_is : starts pair.bytes 1 2097408 idLabel 64 shared = true := by decide +kernel
theorem gid_is : gives 64 "rime/keygen/group" [pid, view.bytes, pub] gid = true := by decide +kernel
theorem handle_is : gives 64 "rime/masked-65/handle" [.replicate 48 0] handle = true := by decide +kernel
theorem lb_is : gives 64 "rime/masked-65/challenges" [ssid, try0.ct ++ (try1.ct ++ try2.ct)] lb = true := by decide +kernel
theorem lengths : key1.length = 32 ∧ key2.length = 32 ∧ coin1.length = 64 ∧ coin2.length = 64 := by decide +kernel
theorem nonzero : rests (2 ^ 16) 6 16 column0 0 ≠ 0 ∧ high (rests q 6 23 sum) 0 ≠ 0 := by decide +kernel
end RimeReal.Values
