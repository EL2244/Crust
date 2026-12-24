import Aggregate.Inner.Proof.Tables.Class
import Aggregate.Inner.Proof.Tables.Size12RunA
import Aggregate.Inner.Proof.Tables.Size12RunB
import Aggregate.Inner.Proof.Tables.Size12RunC
import Aggregate.Inner.Proof.Tables.Size12RunD
import Aggregate.Inner.Proof.Tables.Size12RunE
import Aggregate.Inner.Proof.Tables.Size12RunF
import Aggregate.Inner.Proof.Tables.Size12RunG
import Aggregate.Inner.Proof.Tables.Size12RunH
import Aggregate.Inner.Proof.Tables.Size12RunI
import Aggregate.Inner.Proof.Tables.Size12RunJ
import Aggregate.Inner.Proof.Tables.Size12RunK

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem tested12 : Packed.Tested packed12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    rowCells12_partH.less (by decide +kernel),
    (cellOk12_partG.join
      cellOk12_partH).less (by decide +kernel),
    ((((((rest12_partA.join
      rest12_partB).join
      rest12_partC).join
      rest12_partD).join
      rest12_partE).join
      rest12_partF).join
      rest12_partG).less (by decide +kernel),
    (((deps12_partH.join
      deps12_partI).join
      deps12_partJ).join
      deps12_partK).less (by decide +kernel)⟩

end Aggregate.Iop.Mod.Tables
