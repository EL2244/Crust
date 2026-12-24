import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.RingTables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem cellOk10_8192 : allFrom packed10.cellOk 11 8192 = true := by decide +kernel
theorem cellOk10_10240 : allFrom packed10.cellOk 11 10240 = true := by decide +kernel
theorem rowCells10_1792 : allFrom packed10.rowCells 11 1792 = true := by decide +kernel
theorem rowCells10_3840 : allFrom packed10.rowCells 8 3840 = true := by decide +kernel
theorem deps10_0 : allFrom packed10.deps 10 0 = true := by decide +kernel
theorem deps10_1024 : allFrom packed10.deps 9 1024 = true := by decide +kernel
theorem deps10_1536 : allFrom packed10.deps 8 1536 = true := by decide +kernel
theorem deps10_1792 : allFrom packed10.deps 7 1792 = true := by decide +kernel
theorem deps10_1920 : allFrom packed10.deps 8 1920 = true := by decide +kernel
theorem deps10_2176 : allFrom packed10.deps 9 2176 = true := by decide +kernel
theorem deps10_2688 : allFrom packed10.deps 9 2688 = true := by decide +kernel
theorem deps10_3200 : allFrom packed10.deps 8 3200 = true := by decide +kernel

theorem cellOk10_partE : UpTo packed10.cellOk 8192 12288 :=
  ((UpTo.start _ 8192).more
    cellOk10_8192).more
    cellOk10_10240

theorem rowCells10_partE : UpTo packed10.rowCells 1792 4096 :=
  ((UpTo.start _ 1792).more
    rowCells10_1792).more
    rowCells10_3840

theorem deps10_partE : UpTo packed10.deps 0 3456 :=
  ((((((((UpTo.start _ 0).more
    deps10_0).more
    deps10_1024).more
    deps10_1536).more
    deps10_1792).more
    deps10_1920).more
    deps10_2176).more
    deps10_2688).more
    deps10_3200

end Aggregate.Iop.Inner.Tables
