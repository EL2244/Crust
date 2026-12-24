import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem deps12_19712 : allFrom packed12.deps 11 19712 = true := by decide +kernel
theorem deps12_21760 : allFrom packed12.deps 11 21760 = true := by decide +kernel
theorem deps12_23808 : allFrom packed12.deps 11 23808 = true := by decide +kernel
theorem deps12_25856 : allFrom packed12.deps 11 25856 = true := by decide +kernel
theorem deps12_27904 : allFrom packed12.deps 11 27904 = true := by decide +kernel
theorem deps12_29952 : allFrom packed12.deps 11 29952 = true := by decide +kernel
theorem deps12_32000 : allFrom packed12.deps 9 32000 = true := by decide +kernel
theorem deps12_32512 : allFrom packed12.deps 8 32512 = true := by decide +kernel

theorem deps12_partI : UpTo packed12.deps 19712 32768 :=
  ((((((((UpTo.start _ 19712).more
    deps12_19712).more
    deps12_21760).more
    deps12_23808).more
    deps12_25856).more
    deps12_27904).more
    deps12_29952).more
    deps12_32000).more
    deps12_32512

end Aggregate.Iop.Inner.Tables
