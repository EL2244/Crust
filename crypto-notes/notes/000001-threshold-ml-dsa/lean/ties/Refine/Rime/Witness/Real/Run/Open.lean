import Refine.Rime.Witness.Real.Twin
import Refine.Rime.Witness.Real.Case
import Refine.Rime.Witness.Real.Values
/-! # The kernel opens the cells and combines the responses -/
namespace RimeReal.Values
open Common RimeTwin Fips204.Twin
open Rime (B.bytes ascii format flat)
open Rime.Encoding (le16 frame)
set_option maxRecDepth 100000

theorem open_check : matrixT rho.bytes (fun A => opens A try0 cells0 && opens A try1 cells1 && opens A try2 cells2 &&
    combines A piece1 piece2 sum try0 sigSum) = true := by decide +kernel
end RimeReal.Values
