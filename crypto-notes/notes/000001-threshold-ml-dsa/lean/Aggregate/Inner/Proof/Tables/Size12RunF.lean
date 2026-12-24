import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest12_2980 : allFrom (Packed.rest packed12) 3 2980 = true := by decide +kernel
theorem rest12_2988 : allFrom (Packed.rest packed12) 3 2988 = true := by decide +kernel
theorem rest12_2996 : allFrom (Packed.rest packed12) 3 2996 = true := by decide +kernel
theorem rest12_3004 : allFrom (Packed.rest packed12) 3 3004 = true := by decide +kernel
theorem rest12_3012 : allFrom (Packed.rest packed12) 3 3012 = true := by decide +kernel
theorem rest12_3020 : allFrom (Packed.rest packed12) 4 3020 = true := by decide +kernel
theorem rest12_3036 : allFrom (Packed.rest packed12) 4 3036 = true := by decide +kernel
theorem rest12_3052 : allFrom (Packed.rest packed12) 4 3052 = true := by decide +kernel
theorem rest12_3068 : allFrom (Packed.rest packed12) 4 3068 = true := by decide +kernel
theorem rest12_3084 : allFrom (Packed.rest packed12) 4 3084 = true := by decide +kernel

theorem rest12_partF : UpTo (Packed.rest packed12) 2980 3100 :=
  ((((((((((UpTo.start _ 2980).more
    rest12_2980).more
    rest12_2988).more
    rest12_2996).more
    rest12_3004).more
    rest12_3012).more
    rest12_3020).more
    rest12_3036).more
    rest12_3052).more
    rest12_3068).more
    rest12_3084

end Aggregate.Iop.Mod.Tables
