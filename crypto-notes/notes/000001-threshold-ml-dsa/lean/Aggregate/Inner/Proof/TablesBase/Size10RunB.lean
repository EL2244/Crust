import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest10_1898 : allFrom packed10.rest 4 1898 = true := by decide +kernel
theorem rest10_1914 : allFrom packed10.rest 5 1914 = true := by decide +kernel
theorem rest10_1946 : allFrom packed10.rest 5 1946 = true := by decide +kernel
theorem rest10_1978 : allFrom packed10.rest 3 1978 = true := by decide +kernel
theorem rest10_1986 : allFrom packed10.rest 3 1986 = true := by decide +kernel
theorem rest10_1994 : allFrom packed10.rest 4 1994 = true := by decide +kernel
theorem rest10_2010 : allFrom packed10.rest 3 2010 = true := by decide +kernel
theorem rest10_2018 : allFrom packed10.rest 3 2018 = true := by decide +kernel
theorem rest10_2026 : allFrom packed10.rest 3 2026 = true := by decide +kernel

theorem rest10_partB : UpTo packed10.rest 1898 2034 :=
  (((((((((UpTo.start _ 1898).more
    rest10_1898).more
    rest10_1914).more
    rest10_1946).more
    rest10_1978).more
    rest10_1986).more
    rest10_1994).more
    rest10_2010).more
    rest10_2018).more
    rest10_2026

end Aggregate.Iop.Inner.Tables
