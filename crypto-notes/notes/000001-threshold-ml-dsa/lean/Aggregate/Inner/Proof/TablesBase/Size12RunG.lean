import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem cellOk12_28672 : allFrom packed12.cellOk 11 28672 = true := by decide +kernel
theorem cellOk12_30720 : allFrom packed12.cellOk 10 30720 = true := by decide +kernel
theorem rowCells12_1792 : allFrom packed12.rowCells 11 1792 = true := by decide +kernel
theorem deps12_0 : allFrom packed12.deps 10 0 = true := by decide +kernel
theorem deps12_1024 : allFrom packed12.deps 9 1024 = true := by decide +kernel
theorem deps12_1536 : allFrom packed12.deps 9 1536 = true := by decide +kernel
theorem deps12_2048 : allFrom packed12.deps 9 2048 = true := by decide +kernel
theorem deps12_2560 : allFrom packed12.deps 8 2560 = true := by decide +kernel
theorem deps12_2816 : allFrom packed12.deps 7 2816 = true := by decide +kernel
theorem deps12_2944 : allFrom packed12.deps 7 2944 = true := by decide +kernel

theorem cellOk12_partG : UpTo packed12.cellOk 28672 31744 :=
  ((UpTo.start _ 28672).more
    cellOk12_28672).more
    cellOk12_30720

theorem rowCells12_partG : UpTo packed12.rowCells 1792 3840 :=
  (UpTo.start _ 1792).more
    rowCells12_1792

theorem deps12_partG : UpTo packed12.deps 0 3072 :=
  (((((((UpTo.start _ 0).more
    deps12_0).more
    deps12_1024).more
    deps12_1536).more
    deps12_2048).more
    deps12_2560).more
    deps12_2816).more
    deps12_2944

end Aggregate.Iop.Inner.Tables
