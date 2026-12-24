import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest10_2034 : allFrom packed10.rest 10 2034 = true := by decide +kernel
theorem rest10_3058 : allFrom packed10.rest 8 3058 = true := by decide +kernel
theorem rest10_3314 : allFrom packed10.rest 7 3314 = true := by decide +kernel
theorem rest10_3442 : allFrom packed10.rest 6 3442 = true := by decide +kernel
theorem rest10_3506 : allFrom packed10.rest 4 3506 = true := by decide +kernel
theorem rest10_3522 : allFrom packed10.rest 3 3522 = true := by decide +kernel
theorem rest10_3530 : allFrom packed10.rest 3 3530 = true := by decide +kernel
theorem rest10_3538 : allFrom packed10.rest 3 3538 = true := by decide +kernel
theorem rest10_3546 : allFrom packed10.rest 4 3546 = true := by decide +kernel
theorem rest10_3562 : allFrom packed10.rest 3 3562 = true := by decide +kernel
theorem rest10_3570 : allFrom packed10.rest 3 3570 = true := by decide +kernel

theorem rest10_partC : UpTo packed10.rest 2034 3578 :=
  (((((((((((UpTo.start _ 2034).more
    rest10_2034).more
    rest10_3058).more
    rest10_3314).more
    rest10_3442).more
    rest10_3506).more
    rest10_3522).more
    rest10_3530).more
    rest10_3538).more
    rest10_3546).more
    rest10_3562).more
    rest10_3570

end Aggregate.Iop.Inner.Tables
