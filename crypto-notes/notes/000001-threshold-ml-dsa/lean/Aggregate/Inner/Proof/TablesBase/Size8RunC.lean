import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest8_3643 : allFrom packed8.rest 4 3643 = true := by decide +kernel
theorem rest8_3659 : allFrom packed8.rest 3 3659 = true := by decide +kernel
theorem rest8_3667 : allFrom packed8.rest 3 3667 = true := by decide +kernel
theorem rest8_3675 : allFrom packed8.rest 4 3675 = true := by decide +kernel
theorem rest8_3691 : allFrom packed8.rest 3 3691 = true := by decide +kernel
theorem rest8_3699 : allFrom packed8.rest 3 3699 = true := by decide +kernel
theorem rest8_3707 : allFrom packed8.rest 6 3707 = true := by decide +kernel
theorem rest8_3771 : allFrom packed8.rest 7 3771 = true := by decide +kernel
theorem rest8_3899 : allFrom packed8.rest 8 3899 = true := by decide +kernel

theorem rest8_partC : UpTo packed8.rest 3643 4155 :=
  (((((((((UpTo.start _ 3643).more
    rest8_3643).more
    rest8_3659).more
    rest8_3667).more
    rest8_3675).more
    rest8_3691).more
    rest8_3699).more
    rest8_3707).more
    rest8_3771).more
    rest8_3899

end Aggregate.Iop.Inner.Tables
