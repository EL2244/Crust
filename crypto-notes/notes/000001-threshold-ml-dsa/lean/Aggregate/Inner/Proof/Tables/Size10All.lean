import Aggregate.Inner.Proof.Tables.Class
import Aggregate.Inner.Proof.Tables.Size10RunA
import Aggregate.Inner.Proof.Tables.Size10RunB
import Aggregate.Inner.Proof.Tables.Size10RunC
import Aggregate.Inner.Proof.Tables.Size10RunD
import Aggregate.Inner.Proof.Tables.Size10RunE
import Aggregate.Inner.Proof.Tables.Size10RunF
import Aggregate.Inner.Proof.Tables.Size10RunG
import Aggregate.Inner.Proof.Tables.Size10RunH

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem tested10 : Packed.Tested packed10 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    rowCells10_partG.less (by decide +kernel),
    cellOk10_partF.less (by decide +kernel),
    (((((rest10_partA.join
      rest10_partB).join
      rest10_partC).join
      rest10_partD).join
      rest10_partE).join
      rest10_partF).less (by decide +kernel),
    (deps10_partG.join
      deps10_partH).less (by decide +kernel)⟩

end Aggregate.Iop.Mod.Tables
