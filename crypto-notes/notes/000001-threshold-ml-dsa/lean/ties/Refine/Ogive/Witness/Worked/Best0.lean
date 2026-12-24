import Refine.Rime.Witness.Twin.Best
import Refine.Ogive.Witness.Worked.Values
/-! # The kernel finds the offset of the first attempt -/
namespace Refine.Ogive.Witness.Worked
open RimeTwin
set_option maxRecDepth 100000

theorem best0 : (phasesOf try0.opened dealt.column0 dealt.column1).best 21372 = try0.shift :=
  bestIs_spec (m := 104606) (by decide +kernel)
end Refine.Ogive.Witness.Worked
