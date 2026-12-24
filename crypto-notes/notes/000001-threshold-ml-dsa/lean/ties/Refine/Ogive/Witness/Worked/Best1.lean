import Refine.Rime.Witness.Twin.Best
import Refine.Ogive.Witness.Worked.Values
/-! # The kernel finds the offset of the second attempt -/
namespace Refine.Ogive.Witness.Worked
open RimeTwin
set_option maxRecDepth 100000

theorem best1 : (phasesOf try1.opened dealt.column0 dealt.column1).best 21372 = try1.shift :=
  bestIs_spec (m := 104689) (by decide +kernel)
end Refine.Ogive.Witness.Worked
