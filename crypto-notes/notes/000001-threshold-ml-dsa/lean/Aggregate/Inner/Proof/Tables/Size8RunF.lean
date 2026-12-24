import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rowCells8_3073 : allFrom packed8.rowCells 10 3073 = true := by decide +kernel
theorem deps8_0 : allFrom packed8.deps 11 0 = true := by decide +kernel
theorem deps8_2048 : allFrom packed8.deps 10 2048 = true := by decide +kernel
theorem deps8_3072 : allFrom packed8.deps 8 3072 = true := by decide +kernel
theorem deps8_3328 : allFrom packed8.deps 7 3328 = true := by decide +kernel
theorem deps8_3456 : allFrom packed8.deps 7 3456 = true := by decide +kernel
theorem deps8_3584 : allFrom packed8.deps 8 3584 = true := by decide +kernel
theorem deps8_3840 : allFrom packed8.deps 8 3840 = true := by decide +kernel

theorem rowCells8_partF : UpTo packed8.rowCells 3073 4097 :=
  (UpTo.start _ 3073).more
    rowCells8_3073

theorem deps8_partF : UpTo packed8.deps 0 4096 :=
  (((((((UpTo.start _ 0).more
    deps8_0).more
    deps8_2048).more
    deps8_3072).more
    deps8_3328).more
    deps8_3456).more
    deps8_3584).more
    deps8_3840

end Aggregate.Iop.Mod.Tables
