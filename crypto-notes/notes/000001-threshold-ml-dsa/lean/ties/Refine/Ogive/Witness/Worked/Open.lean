import Refine.Ogive.Witness.Worked.Twin
import Refine.Rime.Witness.Real.Twin
/-! # The kernel opens the cells and combines the responses -/
namespace Refine.Ogive.Witness.Worked
open RimeTwin
open Fips204.Witness (hex)
set_option maxRecDepth 100000

theorem open_check : matrixT dealt.rho (fun A => opens A dealt try0 && opens A dealt try1 &&
    RimeReal.combines A dealt.piece1 dealt.piece2 dealt.sum try1
      (hex 32 0xd9c7bd7bd101e4aa5093a72cae74253f8801bc74168551bfba965669740145d1)) = true := by decide +kernel
end Refine.Ogive.Witness.Worked
