import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.RingTables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem cellOk8_1280 : allFrom packed8.cellOk 11 1280 = true := by decide +kernel
theorem cellOk8_3328 : allFrom packed8.cellOk 11 3328 = true := by decide +kernel
theorem cellOk8_5376 : allFrom packed8.cellOk 10 5376 = true := by decide +kernel
theorem rowCells8_3073 : allFrom packed8.rowCells 10 3073 = true := by decide +kernel
theorem deps8_0 : allFrom packed8.deps 11 0 = true := by decide +kernel
theorem deps8_2048 : allFrom packed8.deps 10 2048 = true := by decide +kernel
theorem deps8_3072 : allFrom packed8.deps 8 3072 = true := by decide +kernel
theorem deps8_3328 : allFrom packed8.deps 8 3328 = true := by decide +kernel
theorem deps8_3584 : allFrom packed8.deps 8 3584 = true := by decide +kernel
theorem deps8_3840 : allFrom packed8.deps 8 3840 = true := by decide +kernel

theorem cellOk8_partD : UpTo packed8.cellOk 1280 6400 :=
  (((UpTo.start _ 1280).more
    cellOk8_1280).more
    cellOk8_3328).more
    cellOk8_5376

theorem rowCells8_partD : UpTo packed8.rowCells 3073 4097 :=
  (UpTo.start _ 3073).more
    rowCells8_3073

theorem deps8_partD : UpTo packed8.deps 0 4096 :=
  ((((((UpTo.start _ 0).more
    deps8_0).more
    deps8_2048).more
    deps8_3072).more
    deps8_3328).more
    deps8_3584).more
    deps8_3840

end Aggregate.Iop.Inner.Tables
