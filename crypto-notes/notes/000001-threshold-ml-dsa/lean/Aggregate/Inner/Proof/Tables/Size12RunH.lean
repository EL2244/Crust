import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem cellOk12_22528 : allFrom packed12.cellOk 11 22528 = true := by decide +kernel
theorem cellOk12_24576 : allFrom packed12.cellOk 11 24576 = true := by decide +kernel
theorem cellOk12_26624 : allFrom packed12.cellOk 11 26624 = true := by decide +kernel
theorem cellOk12_28672 : allFrom packed12.cellOk 11 28672 = true := by decide +kernel
theorem cellOk12_30720 : allFrom packed12.cellOk 10 30720 = true := by decide +kernel
theorem rowCells12_1792 : allFrom packed12.rowCells 11 1792 = true := by decide +kernel
theorem deps12_0 : allFrom packed12.deps 10 0 = true := by decide +kernel
theorem deps12_1024 : allFrom packed12.deps 9 1024 = true := by decide +kernel
theorem deps12_1536 : allFrom packed12.deps 8 1536 = true := by decide +kernel
theorem deps12_1792 : allFrom packed12.deps 7 1792 = true := by decide +kernel

theorem cellOk12_partH : UpTo packed12.cellOk 22528 31744 :=
  (((((UpTo.start _ 22528).more
    cellOk12_22528).more
    cellOk12_24576).more
    cellOk12_26624).more
    cellOk12_28672).more
    cellOk12_30720

theorem rowCells12_partH : UpTo packed12.rowCells 1792 3840 :=
  (UpTo.start _ 1792).more
    rowCells12_1792

theorem deps12_partH : UpTo packed12.deps 0 1920 :=
  ((((UpTo.start _ 0).more
    deps12_0).more
    deps12_1024).more
    deps12_1536).more
    deps12_1792

end Aggregate.Iop.Mod.Tables
