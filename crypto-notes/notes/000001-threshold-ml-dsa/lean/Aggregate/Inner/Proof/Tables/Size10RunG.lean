import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rowCells10_1792 : allFrom packed10.rowCells 11 1792 = true := by decide +kernel
theorem rowCells10_3840 : allFrom packed10.rowCells 8 3840 = true := by decide +kernel
theorem deps10_0 : allFrom packed10.deps 10 0 = true := by decide +kernel
theorem deps10_1024 : allFrom packed10.deps 9 1024 = true := by decide +kernel
theorem deps10_1536 : allFrom packed10.deps 8 1536 = true := by decide +kernel
theorem deps10_1792 : allFrom packed10.deps 7 1792 = true := by decide +kernel
theorem deps10_1920 : allFrom packed10.deps 10 1920 = true := by decide +kernel
theorem deps10_2944 : allFrom packed10.deps 9 2944 = true := by decide +kernel
theorem deps10_3456 : allFrom packed10.deps 8 3456 = true := by decide +kernel
theorem deps10_3712 : allFrom packed10.deps 9 3712 = true := by decide +kernel

theorem rowCells10_partG : UpTo packed10.rowCells 1792 4096 :=
  ((UpTo.start _ 1792).more
    rowCells10_1792).more
    rowCells10_3840

theorem deps10_partG : UpTo packed10.deps 0 4224 :=
  ((((((((UpTo.start _ 0).more
    deps10_0).more
    deps10_1024).more
    deps10_1536).more
    deps10_1792).more
    deps10_1920).more
    deps10_2944).more
    deps10_3456).more
    deps10_3712

end Aggregate.Iop.Mod.Tables
