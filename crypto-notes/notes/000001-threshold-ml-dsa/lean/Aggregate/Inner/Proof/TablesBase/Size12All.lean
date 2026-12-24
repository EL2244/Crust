import Aggregate.Inner.Proof.TablesBase.Size12RunA
import Aggregate.Inner.Proof.TablesBase.Size12RunB
import Aggregate.Inner.Proof.TablesBase.Size12RunC
import Aggregate.Inner.Proof.TablesBase.Size12RunD
import Aggregate.Inner.Proof.TablesBase.Size12RunE
import Aggregate.Inner.Proof.TablesBase.Size12RunF
import Aggregate.Inner.Proof.TablesBase.Size12RunG
import Aggregate.Inner.Proof.TablesBase.Size12RunH
import Aggregate.Inner.Proof.TablesBase.Size12RunI

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem tested12 : packed12.Tested :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    rowCells12_partG.less (by decide +kernel),
    (cellOk12_partF.join cellOk12_partG).less (by decide +kernel),
    (((((rest12_partA.join rest12_partB).join rest12_partC).join rest12_partD).join rest12_partE).join rest12_partF).less (by decide +kernel),
    ((deps12_partG.join deps12_partH).join deps12_partI).less (by decide +kernel)⟩

end Aggregate.Iop.Inner.Tables
