import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Inner.Statement.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem deps10_4224 : allFrom packed10.deps 11 4224 = true := by decide +kernel
theorem deps10_6272 : allFrom packed10.deps 11 6272 = true := by decide +kernel

theorem deps10_partH : UpTo packed10.deps 4224 8320 :=
  ((UpTo.start _ 4224).more
    deps10_4224).more
    deps10_6272

end Aggregate.Iop.Mod.Tables
