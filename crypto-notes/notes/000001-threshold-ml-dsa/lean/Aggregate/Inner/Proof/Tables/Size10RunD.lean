import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest10_3364 : allFrom (Packed.rest packed10) 6 3364 = true := by decide +kernel
theorem rest10_3428 : allFrom (Packed.rest packed10) 6 3428 = true := by decide +kernel
theorem rest10_3492 : allFrom (Packed.rest packed10) 5 3492 = true := by decide +kernel
theorem rest10_3524 : allFrom (Packed.rest packed10) 3 3524 = true := by decide +kernel
theorem rest10_3532 : allFrom (Packed.rest packed10) 3 3532 = true := by decide +kernel
theorem rest10_3540 : allFrom (Packed.rest packed10) 3 3540 = true := by decide +kernel
theorem rest10_3548 : allFrom (Packed.rest packed10) 3 3548 = true := by decide +kernel
theorem rest10_3556 : allFrom (Packed.rest packed10) 3 3556 = true := by decide +kernel
theorem rest10_3564 : allFrom (Packed.rest packed10) 3 3564 = true := by decide +kernel
theorem rest10_3572 : allFrom (Packed.rest packed10) 3 3572 = true := by decide +kernel

theorem rest10_partD : UpTo (Packed.rest packed10) 3364 3580 :=
  ((((((((((UpTo.start _ 3364).more
    rest10_3364).more
    rest10_3428).more
    rest10_3492).more
    rest10_3524).more
    rest10_3532).more
    rest10_3540).more
    rest10_3548).more
    rest10_3556).more
    rest10_3564).more
    rest10_3572

end Aggregate.Iop.Mod.Tables
