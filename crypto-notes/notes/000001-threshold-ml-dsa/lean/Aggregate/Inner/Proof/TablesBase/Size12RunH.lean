import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem deps12_3072 : allFrom packed12.deps 8 3072 = true := by decide +kernel
theorem deps12_3328 : allFrom packed12.deps 11 3328 = true := by decide +kernel
theorem deps12_5376 : allFrom packed12.deps 11 5376 = true := by decide +kernel
theorem deps12_7424 : allFrom packed12.deps 11 7424 = true := by decide +kernel
theorem deps12_9472 : allFrom packed12.deps 11 9472 = true := by decide +kernel
theorem deps12_11520 : allFrom packed12.deps 11 11520 = true := by decide +kernel
theorem deps12_13568 : allFrom packed12.deps 11 13568 = true := by decide +kernel
theorem deps12_15616 : allFrom packed12.deps 11 15616 = true := by decide +kernel
theorem deps12_17664 : allFrom packed12.deps 11 17664 = true := by decide +kernel

theorem deps12_partH : UpTo packed12.deps 3072 19712 :=
  (((((((((UpTo.start _ 3072).more
    deps12_3072).more
    deps12_3328).more
    deps12_5376).more
    deps12_7424).more
    deps12_9472).more
    deps12_11520).more
    deps12_13568).more
    deps12_15616).more
    deps12_17664

end Aggregate.Iop.Inner.Tables
