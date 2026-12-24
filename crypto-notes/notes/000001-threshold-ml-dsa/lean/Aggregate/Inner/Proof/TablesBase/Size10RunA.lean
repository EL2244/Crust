import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest10_1792 : allFrom packed10.rest 1 1792 = true := by decide +kernel
theorem rest10_1794 : allFrom packed10.rest 3 1794 = true := by decide +kernel
theorem rest10_1802 : allFrom packed10.rest 4 1802 = true := by decide +kernel
theorem rest10_1818 : allFrom packed10.rest 4 1818 = true := by decide +kernel
theorem rest10_1834 : allFrom packed10.rest 4 1834 = true := by decide +kernel
theorem rest10_1850 : allFrom packed10.rest 4 1850 = true := by decide +kernel
theorem rest10_1866 : allFrom packed10.rest 4 1866 = true := by decide +kernel
theorem rest10_1882 : allFrom packed10.rest 4 1882 = true := by decide +kernel

theorem rest10_partA : UpTo packed10.rest 1792 1898 :=
  ((((((((UpTo.start _ 1792).more
    rest10_1792).more
    rest10_1794).more
    rest10_1802).more
    rest10_1818).more
    rest10_1834).more
    rest10_1850).more
    rest10_1866).more
    rest10_1882

end Aggregate.Iop.Inner.Tables
