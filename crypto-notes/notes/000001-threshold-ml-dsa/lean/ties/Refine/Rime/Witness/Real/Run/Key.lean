import Refine.Rime.Witness.Real.Twin
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel forms the key -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem key_check : matrixT rho.bytes (fun A => keys A rho.bytes (rho.bytes ++ sid.bytes ++ (own1 ++ shared ++ own2)) piece2 piece1 sum pub keySum
    (format [] message) mu && columns A column0 column1) = true := by decide +kernel
end RimeReal.Values
