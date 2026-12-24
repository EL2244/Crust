import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest8_3795 : allFrom (Packed.rest packed8) 4 3795 = true := by decide +kernel
theorem rest8_3811 : allFrom (Packed.rest packed8) 4 3811 = true := by decide +kernel
theorem rest8_3827 : allFrom (Packed.rest packed8) 3 3827 = true := by decide +kernel
theorem rest8_3835 : allFrom (Packed.rest packed8) 5 3835 = true := by decide +kernel
theorem rest8_3867 : allFrom (Packed.rest packed8) 4 3867 = true := by decide +kernel
theorem rest8_3883 : allFrom (Packed.rest packed8) 6 3883 = true := by decide +kernel
theorem rest8_3947 : allFrom (Packed.rest packed8) 7 3947 = true := by decide +kernel
theorem cellOk8_1280 : allFrom packed8.cellOk 11 1280 = true := by decide +kernel
theorem cellOk8_3328 : allFrom packed8.cellOk 11 3328 = true := by decide +kernel
theorem cellOk8_5376 : allFrom packed8.cellOk 9 5376 = true := by decide +kernel

theorem rest8_partE : UpTo (Packed.rest packed8) 3795 4075 :=
  (((((((UpTo.start _ 3795).more
    rest8_3795).more
    rest8_3811).more
    rest8_3827).more
    rest8_3835).more
    rest8_3867).more
    rest8_3883).more
    rest8_3947

theorem cellOk8_partE : UpTo packed8.cellOk 1280 5888 :=
  (((UpTo.start _ 1280).more
    cellOk8_1280).more
    cellOk8_3328).more
    cellOk8_5376

end Aggregate.Iop.Mod.Tables
