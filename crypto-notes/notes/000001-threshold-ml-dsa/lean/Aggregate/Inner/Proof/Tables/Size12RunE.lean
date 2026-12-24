import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest12_2900 : allFrom (Packed.rest packed12) 3 2900 = true := by decide +kernel
theorem rest12_2908 : allFrom (Packed.rest packed12) 3 2908 = true := by decide +kernel
theorem rest12_2916 : allFrom (Packed.rest packed12) 3 2916 = true := by decide +kernel
theorem rest12_2924 : allFrom (Packed.rest packed12) 3 2924 = true := by decide +kernel
theorem rest12_2932 : allFrom (Packed.rest packed12) 3 2932 = true := by decide +kernel
theorem rest12_2940 : allFrom (Packed.rest packed12) 3 2940 = true := by decide +kernel
theorem rest12_2948 : allFrom (Packed.rest packed12) 3 2948 = true := by decide +kernel
theorem rest12_2956 : allFrom (Packed.rest packed12) 3 2956 = true := by decide +kernel
theorem rest12_2964 : allFrom (Packed.rest packed12) 3 2964 = true := by decide +kernel
theorem rest12_2972 : allFrom (Packed.rest packed12) 3 2972 = true := by decide +kernel

theorem rest12_partE : UpTo (Packed.rest packed12) 2900 2980 :=
  ((((((((((UpTo.start _ 2900).more
    rest12_2900).more
    rest12_2908).more
    rest12_2916).more
    rest12_2924).more
    rest12_2932).more
    rest12_2940).more
    rest12_2948).more
    rest12_2956).more
    rest12_2964).more
    rest12_2972

end Aggregate.Iop.Mod.Tables
