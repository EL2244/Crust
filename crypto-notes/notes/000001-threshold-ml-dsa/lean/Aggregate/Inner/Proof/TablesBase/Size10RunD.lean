import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest10_3578 : allFrom packed10.rest 3 3578 = true := by decide +kernel
theorem rest10_3586 : allFrom packed10.rest 5 3586 = true := by decide +kernel
theorem rest10_3618 : allFrom packed10.rest 5 3618 = true := by decide +kernel
theorem rest10_3650 : allFrom packed10.rest 5 3650 = true := by decide +kernel
theorem rest10_3682 : allFrom packed10.rest 6 3682 = true := by decide +kernel
theorem rest10_3746 : allFrom packed10.rest 6 3746 = true := by decide +kernel
theorem rest10_3810 : allFrom packed10.rest 8 3810 = true := by decide +kernel
theorem cellOk10_4096 : allFrom packed10.cellOk 11 4096 = true := by decide +kernel
theorem cellOk10_6144 : allFrom packed10.cellOk 11 6144 = true := by decide +kernel

theorem rest10_partD : UpTo packed10.rest 3578 4066 :=
  (((((((UpTo.start _ 3578).more
    rest10_3578).more
    rest10_3586).more
    rest10_3618).more
    rest10_3650).more
    rest10_3682).more
    rest10_3746).more
    rest10_3810

theorem cellOk10_partD : UpTo packed10.cellOk 4096 8192 :=
  ((UpTo.start _ 4096).more
    cellOk10_4096).more
    cellOk10_6144

end Aggregate.Iop.Inner.Tables
