import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest10_1924 : allFrom (Packed.rest packed10) 5 1924 = true := by decide +kernel
theorem rest10_1956 : allFrom (Packed.rest packed10) 4 1956 = true := by decide +kernel
theorem rest10_1972 : allFrom (Packed.rest packed10) 3 1972 = true := by decide +kernel
theorem rest10_1980 : allFrom (Packed.rest packed10) 3 1980 = true := by decide +kernel
theorem rest10_1988 : allFrom (Packed.rest packed10) 3 1988 = true := by decide +kernel
theorem rest10_1996 : allFrom (Packed.rest packed10) 3 1996 = true := by decide +kernel
theorem rest10_2004 : allFrom (Packed.rest packed10) 3 2004 = true := by decide +kernel
theorem rest10_2012 : allFrom (Packed.rest packed10) 3 2012 = true := by decide +kernel
theorem rest10_2020 : allFrom (Packed.rest packed10) 3 2020 = true := by decide +kernel
theorem rest10_2028 : allFrom (Packed.rest packed10) 3 2028 = true := by decide +kernel

theorem rest10_partB : UpTo (Packed.rest packed10) 1924 2036 :=
  ((((((((((UpTo.start _ 1924).more
    rest10_1924).more
    rest10_1956).more
    rest10_1972).more
    rest10_1980).more
    rest10_1988).more
    rest10_1996).more
    rest10_2004).more
    rest10_2012).more
    rest10_2020).more
    rest10_2028

end Aggregate.Iop.Mod.Tables
