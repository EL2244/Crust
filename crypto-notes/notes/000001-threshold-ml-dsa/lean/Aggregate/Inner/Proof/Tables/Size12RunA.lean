import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest12_1792 : allFrom (Packed.rest packed12) 1 1792 = true := by decide +kernel
theorem rest12_1794 : allFrom (Packed.rest packed12) 1 1794 = true := by decide +kernel
theorem rest12_1796 : allFrom (Packed.rest packed12) 6 1796 = true := by decide +kernel
theorem rest12_1860 : allFrom (Packed.rest packed12) 7 1860 = true := by decide +kernel
theorem rest12_1988 : allFrom (Packed.rest packed12) 3 1988 = true := by decide +kernel
theorem rest12_1996 : allFrom (Packed.rest packed12) 3 1996 = true := by decide +kernel
theorem rest12_2004 : allFrom (Packed.rest packed12) 3 2004 = true := by decide +kernel
theorem rest12_2012 : allFrom (Packed.rest packed12) 3 2012 = true := by decide +kernel
theorem rest12_2020 : allFrom (Packed.rest packed12) 3 2020 = true := by decide +kernel
theorem rest12_2028 : allFrom (Packed.rest packed12) 3 2028 = true := by decide +kernel

theorem rest12_partA : UpTo (Packed.rest packed12) 1792 2036 :=
  ((((((((((UpTo.start _ 1792).more
    rest12_1792).more
    rest12_1794).more
    rest12_1796).more
    rest12_1860).more
    rest12_1988).more
    rest12_1996).more
    rest12_2004).more
    rest12_2012).more
    rest12_2020).more
    rest12_2028

end Aggregate.Iop.Mod.Tables
