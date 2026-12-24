import Refine.Rime.Witness.Twin.Draw
import Refine.Rime.Witness.Twin.CheckKey
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel draws the pieces and checks them -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem piece1_drawn : pieceIs pieceKey1 pieceLabel1 piece1 = true := by decide +kernel
theorem piece1_checks : checks piece1 = true := by decide +kernel
theorem piece2_drawn : pieceIs pieceKey2 pieceLabel2 piece2 = true := by decide +kernel
theorem piece2_checks : checks piece2 = true := by decide +kernel
end RimeReal.Values
