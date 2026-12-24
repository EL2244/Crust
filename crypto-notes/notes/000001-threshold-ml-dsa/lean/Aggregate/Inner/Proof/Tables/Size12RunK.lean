import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem deps12_31104 : allFrom packed12.deps 11 31104 = true := by decide +kernel

theorem deps12_partK : UpTo packed12.deps 31104 33152 :=
  (UpTo.start _ 31104).more
    deps12_31104

end Aggregate.Iop.Mod.Tables
