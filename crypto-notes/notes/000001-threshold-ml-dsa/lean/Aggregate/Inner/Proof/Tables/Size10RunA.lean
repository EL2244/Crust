import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest10_1792 : allFrom (Packed.rest packed10) 1 1792 = true := by decide +kernel
theorem rest10_1794 : allFrom (Packed.rest packed10) 1 1794 = true := by decide +kernel
theorem rest10_1796 : allFrom (Packed.rest packed10) 4 1796 = true := by decide +kernel
theorem rest10_1812 : allFrom (Packed.rest packed10) 4 1812 = true := by decide +kernel
theorem rest10_1828 : allFrom (Packed.rest packed10) 4 1828 = true := by decide +kernel
theorem rest10_1844 : allFrom (Packed.rest packed10) 4 1844 = true := by decide +kernel
theorem rest10_1860 : allFrom (Packed.rest packed10) 4 1860 = true := by decide +kernel
theorem rest10_1876 : allFrom (Packed.rest packed10) 4 1876 = true := by decide +kernel
theorem rest10_1892 : allFrom (Packed.rest packed10) 4 1892 = true := by decide +kernel
theorem rest10_1908 : allFrom (Packed.rest packed10) 4 1908 = true := by decide +kernel

theorem rest10_partA : UpTo (Packed.rest packed10) 1792 1924 :=
  ((((((((((UpTo.start _ 1792).more
    rest10_1792).more
    rest10_1794).more
    rest10_1796).more
    rest10_1812).more
    rest10_1828).more
    rest10_1844).more
    rest10_1860).more
    rest10_1876).more
    rest10_1892).more
    rest10_1908

end Aggregate.Iop.Mod.Tables
