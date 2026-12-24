import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest12_2484 : allFrom (Packed.rest packed12) 6 2484 = true := by decide +kernel
theorem rest12_2548 : allFrom (Packed.rest packed12) 6 2548 = true := by decide +kernel
theorem rest12_2612 : allFrom (Packed.rest packed12) 6 2612 = true := by decide +kernel
theorem rest12_2676 : allFrom (Packed.rest packed12) 4 2676 = true := by decide +kernel
theorem rest12_2692 : allFrom (Packed.rest packed12) 4 2692 = true := by decide +kernel
theorem rest12_2708 : allFrom (Packed.rest packed12) 4 2708 = true := by decide +kernel
theorem rest12_2724 : allFrom (Packed.rest packed12) 4 2724 = true := by decide +kernel
theorem rest12_2740 : allFrom (Packed.rest packed12) 4 2740 = true := by decide +kernel
theorem rest12_2756 : allFrom (Packed.rest packed12) 4 2756 = true := by decide +kernel
theorem rest12_2772 : allFrom (Packed.rest packed12) 4 2772 = true := by decide +kernel

theorem rest12_partC : UpTo (Packed.rest packed12) 2484 2788 :=
  ((((((((((UpTo.start _ 2484).more
    rest12_2484).more
    rest12_2548).more
    rest12_2612).more
    rest12_2676).more
    rest12_2692).more
    rest12_2708).more
    rest12_2724).more
    rest12_2740).more
    rest12_2756).more
    rest12_2772

end Aggregate.Iop.Mod.Tables
