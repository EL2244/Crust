import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest12_2036 : allFrom (Packed.rest packed12) 5 2036 = true := by decide +kernel
theorem rest12_2068 : allFrom (Packed.rest packed12) 6 2068 = true := by decide +kernel
theorem rest12_2132 : allFrom (Packed.rest packed12) 6 2132 = true := by decide +kernel
theorem rest12_2196 : allFrom (Packed.rest packed12) 5 2196 = true := by decide +kernel
theorem rest12_2228 : allFrom (Packed.rest packed12) 4 2228 = true := by decide +kernel
theorem rest12_2244 : allFrom (Packed.rest packed12) 4 2244 = true := by decide +kernel
theorem rest12_2260 : allFrom (Packed.rest packed12) 4 2260 = true := by decide +kernel
theorem rest12_2276 : allFrom (Packed.rest packed12) 4 2276 = true := by decide +kernel
theorem rest12_2292 : allFrom (Packed.rest packed12) 7 2292 = true := by decide +kernel
theorem rest12_2420 : allFrom (Packed.rest packed12) 6 2420 = true := by decide +kernel

theorem rest12_partB : UpTo (Packed.rest packed12) 2036 2484 :=
  ((((((((((UpTo.start _ 2036).more
    rest12_2036).more
    rest12_2068).more
    rest12_2132).more
    rest12_2196).more
    rest12_2228).more
    rest12_2244).more
    rest12_2260).more
    rest12_2276).more
    rest12_2292).more
    rest12_2420

end Aggregate.Iop.Mod.Tables
