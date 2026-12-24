import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest12_3146 : allFrom packed12.rest 4 3146 = true := by decide +kernel
theorem rest12_3162 : allFrom packed12.rest 4 3162 = true := by decide +kernel
theorem rest12_3178 : allFrom packed12.rest 7 3178 = true := by decide +kernel
theorem rest12_3306 : allFrom packed12.rest 8 3306 = true := by decide +kernel
theorem cellOk12_20480 : allFrom packed12.cellOk 11 20480 = true := by decide +kernel
theorem cellOk12_22528 : allFrom packed12.cellOk 11 22528 = true := by decide +kernel
theorem cellOk12_24576 : allFrom packed12.cellOk 11 24576 = true := by decide +kernel
theorem cellOk12_26624 : allFrom packed12.cellOk 11 26624 = true := by decide +kernel

theorem rest12_partF : UpTo packed12.rest 3146 3562 :=
  ((((UpTo.start _ 3146).more
    rest12_3146).more
    rest12_3162).more
    rest12_3178).more
    rest12_3306

theorem cellOk12_partF : UpTo packed12.cellOk 20480 28672 :=
  ((((UpTo.start _ 20480).more
    cellOk12_20480).more
    cellOk12_22528).more
    cellOk12_24576).more
    cellOk12_26624

end Aggregate.Iop.Inner.Tables
