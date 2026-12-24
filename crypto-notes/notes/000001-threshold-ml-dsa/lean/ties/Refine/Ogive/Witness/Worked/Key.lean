import Refine.Ogive.Witness.Worked.Twin
/-! # The kernel forms the key -/
namespace Refine.Ogive.Witness.Worked
open RimeTwin
set_option maxRecDepth 100000

theorem key_check : matrixT dealt.rho (fun A => keys A dealt [] (Rime.ascii "m1")) = true := by decide +kernel
end Refine.Ogive.Witness.Worked
