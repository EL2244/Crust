import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest10_3580 : allFrom (Packed.rest packed10) 3 3580 = true := by decide +kernel
theorem rest10_3588 : allFrom (Packed.rest packed10) 3 3588 = true := by decide +kernel
theorem rest10_3596 : allFrom (Packed.rest packed10) 4 3596 = true := by decide +kernel
theorem rest10_3612 : allFrom (Packed.rest packed10) 4 3612 = true := by decide +kernel
theorem rest10_3628 : allFrom (Packed.rest packed10) 4 3628 = true := by decide +kernel
theorem rest10_3644 : allFrom (Packed.rest packed10) 4 3644 = true := by decide +kernel
theorem rest10_3660 : allFrom (Packed.rest packed10) 4 3660 = true := by decide +kernel
theorem rest10_3676 : allFrom (Packed.rest packed10) 4 3676 = true := by decide +kernel
theorem rest10_3692 : allFrom (Packed.rest packed10) 4 3692 = true := by decide +kernel
theorem rest10_3708 : allFrom (Packed.rest packed10) 6 3708 = true := by decide +kernel

theorem rest10_partE : UpTo (Packed.rest packed10) 3580 3772 :=
  ((((((((((UpTo.start _ 3580).more
    rest10_3580).more
    rest10_3588).more
    rest10_3596).more
    rest10_3612).more
    rest10_3628).more
    rest10_3644).more
    rest10_3660).more
    rest10_3676).more
    rest10_3692).more
    rest10_3708

end Aggregate.Iop.Mod.Tables
