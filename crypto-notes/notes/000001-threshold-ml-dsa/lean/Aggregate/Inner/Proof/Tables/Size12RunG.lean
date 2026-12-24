import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest12_3100 : allFrom (Packed.rest packed12) 4 3100 = true := by decide +kernel
theorem rest12_3116 : allFrom (Packed.rest packed12) 4 3116 = true := by decide +kernel
theorem rest12_3132 : allFrom (Packed.rest packed12) 4 3132 = true := by decide +kernel
theorem rest12_3148 : allFrom (Packed.rest packed12) 4 3148 = true := by decide +kernel
theorem rest12_3164 : allFrom (Packed.rest packed12) 4 3164 = true := by decide +kernel
theorem rest12_3180 : allFrom (Packed.rest packed12) 6 3180 = true := by decide +kernel
theorem rest12_3244 : allFrom (Packed.rest packed12) 6 3244 = true := by decide +kernel
theorem rest12_3308 : allFrom (Packed.rest packed12) 7 3308 = true := by decide +kernel
theorem rest12_3436 : allFrom (Packed.rest packed12) 7 3436 = true := by decide +kernel
theorem cellOk12_20480 : allFrom packed12.cellOk 11 20480 = true := by decide +kernel

theorem rest12_partG : UpTo (Packed.rest packed12) 3100 3564 :=
  (((((((((UpTo.start _ 3100).more
    rest12_3100).more
    rest12_3116).more
    rest12_3132).more
    rest12_3148).more
    rest12_3164).more
    rest12_3180).more
    rest12_3244).more
    rest12_3308).more
    rest12_3436

theorem cellOk12_partG : UpTo packed12.cellOk 20480 22528 :=
  (UpTo.start _ 20480).more
    cellOk12_20480

end Aggregate.Iop.Mod.Tables
