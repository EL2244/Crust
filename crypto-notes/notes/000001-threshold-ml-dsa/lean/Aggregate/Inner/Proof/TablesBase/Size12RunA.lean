import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest12_1792 : allFrom packed12.rest 1 1792 = true := by decide +kernel
theorem rest12_1794 : allFrom packed12.rest 6 1794 = true := by decide +kernel
theorem rest12_1858 : allFrom packed12.rest 7 1858 = true := by decide +kernel
theorem rest12_1986 : allFrom packed12.rest 4 1986 = true := by decide +kernel
theorem rest12_2002 : allFrom packed12.rest 3 2002 = true := by decide +kernel
theorem rest12_2010 : allFrom packed12.rest 3 2010 = true := by decide +kernel
theorem rest12_2018 : allFrom packed12.rest 3 2018 = true := by decide +kernel
theorem rest12_2026 : allFrom packed12.rest 3 2026 = true := by decide +kernel
theorem rest12_2034 : allFrom packed12.rest 6 2034 = true := by decide +kernel
theorem rest12_2098 : allFrom packed12.rest 7 2098 = true := by decide +kernel

theorem rest12_partA : UpTo packed12.rest 1792 2226 :=
  ((((((((((UpTo.start _ 1792).more
    rest12_1792).more
    rest12_1794).more
    rest12_1858).more
    rest12_1986).more
    rest12_2002).more
    rest12_2010).more
    rest12_2018).more
    rest12_2026).more
    rest12_2034).more
    rest12_2098

end Aggregate.Iop.Inner.Tables
