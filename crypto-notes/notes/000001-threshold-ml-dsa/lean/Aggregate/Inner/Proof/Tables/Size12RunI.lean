import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem deps12_1920 : allFrom packed12.deps 6 1920 = true := by decide +kernel
theorem deps12_1984 : allFrom packed12.deps 9 1984 = true := by decide +kernel
theorem deps12_2496 : allFrom packed12.deps 8 2496 = true := by decide +kernel
theorem deps12_2752 : allFrom packed12.deps 6 2752 = true := by decide +kernel
theorem deps12_2816 : allFrom packed12.deps 7 2816 = true := by decide +kernel
theorem deps12_2944 : allFrom packed12.deps 9 2944 = true := by decide +kernel
theorem deps12_3456 : allFrom packed12.deps 10 3456 = true := by decide +kernel
theorem deps12_4480 : allFrom packed12.deps 11 4480 = true := by decide +kernel
theorem deps12_6528 : allFrom packed12.deps 11 6528 = true := by decide +kernel
theorem deps12_8576 : allFrom packed12.deps 11 8576 = true := by decide +kernel

theorem deps12_partI : UpTo packed12.deps 1920 10624 :=
  ((((((((((UpTo.start _ 1920).more
    deps12_1920).more
    deps12_1984).more
    deps12_2496).more
    deps12_2752).more
    deps12_2816).more
    deps12_2944).more
    deps12_3456).more
    deps12_4480).more
    deps12_6528).more
    deps12_8576

end Aggregate.Iop.Mod.Tables
