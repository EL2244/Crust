import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest8_3603 : allFrom (Packed.rest packed8) 4 3603 = true := by decide +kernel
theorem rest8_3619 : allFrom (Packed.rest packed8) 3 3619 = true := by decide +kernel
theorem rest8_3627 : allFrom (Packed.rest packed8) 3 3627 = true := by decide +kernel
theorem rest8_3635 : allFrom (Packed.rest packed8) 3 3635 = true := by decide +kernel
theorem rest8_3643 : allFrom (Packed.rest packed8) 3 3643 = true := by decide +kernel
theorem rest8_3651 : allFrom (Packed.rest packed8) 3 3651 = true := by decide +kernel
theorem rest8_3659 : allFrom (Packed.rest packed8) 3 3659 = true := by decide +kernel
theorem rest8_3667 : allFrom (Packed.rest packed8) 3 3667 = true := by decide +kernel
theorem rest8_3675 : allFrom (Packed.rest packed8) 3 3675 = true := by decide +kernel
theorem rest8_3683 : allFrom (Packed.rest packed8) 3 3683 = true := by decide +kernel

theorem rest8_partC : UpTo (Packed.rest packed8) 3603 3691 :=
  ((((((((((UpTo.start _ 3603).more
    rest8_3603).more
    rest8_3619).more
    rest8_3627).more
    rest8_3635).more
    rest8_3643).more
    rest8_3651).more
    rest8_3659).more
    rest8_3667).more
    rest8_3675).more
    rest8_3683

end Aggregate.Iop.Mod.Tables
