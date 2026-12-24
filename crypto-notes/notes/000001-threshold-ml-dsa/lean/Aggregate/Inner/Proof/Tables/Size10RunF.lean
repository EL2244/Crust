import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest10_3772 : allFrom (Packed.rest packed10) 5 3772 = true := by decide +kernel
theorem rest10_3804 : allFrom (Packed.rest packed10) 4 3804 = true := by decide +kernel
theorem rest10_3820 : allFrom (Packed.rest packed10) 4 3820 = true := by decide +kernel
theorem rest10_3836 : allFrom (Packed.rest packed10) 4 3836 = true := by decide +kernel
theorem rest10_3852 : allFrom (Packed.rest packed10) 7 3852 = true := by decide +kernel
theorem rest10_3980 : allFrom (Packed.rest packed10) 6 3980 = true := by decide +kernel
theorem cellOk10_4096 : allFrom packed10.cellOk 11 4096 = true := by decide +kernel
theorem cellOk10_6144 : allFrom packed10.cellOk 11 6144 = true := by decide +kernel
theorem cellOk10_8192 : allFrom packed10.cellOk 11 8192 = true := by decide +kernel
theorem cellOk10_10240 : allFrom packed10.cellOk 10 10240 = true := by decide +kernel

theorem rest10_partF : UpTo (Packed.rest packed10) 3772 4044 :=
  ((((((UpTo.start _ 3772).more
    rest10_3772).more
    rest10_3804).more
    rest10_3820).more
    rest10_3836).more
    rest10_3852).more
    rest10_3980

theorem cellOk10_partF : UpTo packed10.cellOk 4096 11264 :=
  ((((UpTo.start _ 4096).more
    cellOk10_4096).more
    cellOk10_6144).more
    cellOk10_8192).more
    cellOk10_10240

end Aggregate.Iop.Mod.Tables
