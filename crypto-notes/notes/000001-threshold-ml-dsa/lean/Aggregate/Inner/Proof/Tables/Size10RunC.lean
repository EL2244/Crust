import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest10_2036 : allFrom (Packed.rest packed10) 7 2036 = true := by decide +kernel
theorem rest10_2164 : allFrom (Packed.rest packed10) 9 2164 = true := by decide +kernel
theorem rest10_2676 : allFrom (Packed.rest packed10) 8 2676 = true := by decide +kernel
theorem rest10_2932 : allFrom (Packed.rest packed10) 7 2932 = true := by decide +kernel
theorem rest10_3060 : allFrom (Packed.rest packed10) 5 3060 = true := by decide +kernel
theorem rest10_3092 : allFrom (Packed.rest packed10) 4 3092 = true := by decide +kernel
theorem rest10_3108 : allFrom (Packed.rest packed10) 6 3108 = true := by decide +kernel
theorem rest10_3172 : allFrom (Packed.rest packed10) 6 3172 = true := by decide +kernel
theorem rest10_3236 : allFrom (Packed.rest packed10) 6 3236 = true := by decide +kernel
theorem rest10_3300 : allFrom (Packed.rest packed10) 6 3300 = true := by decide +kernel

theorem rest10_partC : UpTo (Packed.rest packed10) 2036 3364 :=
  ((((((((((UpTo.start _ 2036).more
    rest10_2036).more
    rest10_2164).more
    rest10_2676).more
    rest10_2932).more
    rest10_3060).more
    rest10_3092).more
    rest10_3108).more
    rest10_3172).more
    rest10_3236).more
    rest10_3300

end Aggregate.Iop.Mod.Tables
