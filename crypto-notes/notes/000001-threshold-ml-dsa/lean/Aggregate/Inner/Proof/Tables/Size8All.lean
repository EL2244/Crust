import Aggregate.Inner.Proof.Tables.Class
import Aggregate.Inner.Proof.Tables.Size8RunA
import Aggregate.Inner.Proof.Tables.Size8RunB
import Aggregate.Inner.Proof.Tables.Size8RunC
import Aggregate.Inner.Proof.Tables.Size8RunD
import Aggregate.Inner.Proof.Tables.Size8RunE
import Aggregate.Inner.Proof.Tables.Size8RunF

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem tested8 : Packed.Tested packed8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    rowCells8_partF.less (by decide +kernel),
    cellOk8_partE.less (by decide +kernel),
    ((((rest8_partA.join
      rest8_partB).join
      rest8_partC).join
      rest8_partD).join
      rest8_partE).less (by decide +kernel),
    deps8_partF.less (by decide +kernel)⟩

end Aggregate.Iop.Mod.Tables
