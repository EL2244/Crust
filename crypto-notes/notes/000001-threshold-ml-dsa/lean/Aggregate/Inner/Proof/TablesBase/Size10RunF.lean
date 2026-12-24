import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.RingTables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem deps10_3456 : allFrom packed10.deps 8 3456 = true := by decide +kernel
theorem deps10_3712 : allFrom packed10.deps 10 3712 = true := by decide +kernel
theorem deps10_4736 : allFrom packed10.deps 11 4736 = true := by decide +kernel
theorem deps10_6784 : allFrom packed10.deps 10 6784 = true := by decide +kernel
theorem deps10_7808 : allFrom packed10.deps 8 7808 = true := by decide +kernel
theorem deps10_8064 : allFrom packed10.deps 7 8064 = true := by decide +kernel

theorem deps10_partF : UpTo packed10.deps 3456 8192 :=
  ((((((UpTo.start _ 3456).more
    deps10_3456).more
    deps10_3712).more
    deps10_4736).more
    deps10_6784).more
    deps10_7808).more
    deps10_8064

end Aggregate.Iop.Inner.Tables
