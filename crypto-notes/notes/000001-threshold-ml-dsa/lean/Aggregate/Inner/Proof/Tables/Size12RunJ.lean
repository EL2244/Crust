import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem deps12_10624 : allFrom packed12.deps 11 10624 = true := by decide +kernel
theorem deps12_12672 : allFrom packed12.deps 11 12672 = true := by decide +kernel
theorem deps12_14720 : allFrom packed12.deps 11 14720 = true := by decide +kernel
theorem deps12_16768 : allFrom packed12.deps 11 16768 = true := by decide +kernel
theorem deps12_18816 : allFrom packed12.deps 11 18816 = true := by decide +kernel
theorem deps12_20864 : allFrom packed12.deps 11 20864 = true := by decide +kernel
theorem deps12_22912 : allFrom packed12.deps 11 22912 = true := by decide +kernel
theorem deps12_24960 : allFrom packed12.deps 11 24960 = true := by decide +kernel
theorem deps12_27008 : allFrom packed12.deps 11 27008 = true := by decide +kernel
theorem deps12_29056 : allFrom packed12.deps 11 29056 = true := by decide +kernel

theorem deps12_partJ : UpTo packed12.deps 10624 31104 :=
  ((((((((((UpTo.start _ 10624).more
    deps12_10624).more
    deps12_12672).more
    deps12_14720).more
    deps12_16768).more
    deps12_18816).more
    deps12_20864).more
    deps12_22912).more
    deps12_24960).more
    deps12_27008).more
    deps12_29056

end Aggregate.Iop.Mod.Tables
