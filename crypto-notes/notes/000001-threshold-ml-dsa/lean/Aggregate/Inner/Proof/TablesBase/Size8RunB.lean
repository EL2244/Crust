import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest8_3499 : allFrom packed8.rest 4 3499 = true := by decide +kernel
theorem rest8_3515 : allFrom packed8.rest 4 3515 = true := by decide +kernel
theorem rest8_3531 : allFrom packed8.rest 4 3531 = true := by decide +kernel
theorem rest8_3547 : allFrom packed8.rest 5 3547 = true := by decide +kernel
theorem rest8_3579 : allFrom packed8.rest 4 3579 = true := by decide +kernel
theorem rest8_3595 : allFrom packed8.rest 3 3595 = true := by decide +kernel
theorem rest8_3603 : allFrom packed8.rest 3 3603 = true := by decide +kernel
theorem rest8_3611 : allFrom packed8.rest 4 3611 = true := by decide +kernel
theorem rest8_3627 : allFrom packed8.rest 3 3627 = true := by decide +kernel
theorem rest8_3635 : allFrom packed8.rest 3 3635 = true := by decide +kernel

theorem rest8_partB : UpTo packed8.rest 3499 3643 :=
  ((((((((((UpTo.start _ 3499).more
    rest8_3499).more
    rest8_3515).more
    rest8_3531).more
    rest8_3547).more
    rest8_3579).more
    rest8_3595).more
    rest8_3603).more
    rest8_3611).more
    rest8_3627).more
    rest8_3635

end Aggregate.Iop.Inner.Tables
