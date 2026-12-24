import Aggregate.Inner.Proof.TablesBase.Size8RunA
import Aggregate.Inner.Proof.TablesBase.Size8RunB
import Aggregate.Inner.Proof.TablesBase.Size8RunC
import Aggregate.Inner.Proof.TablesBase.Size8RunD

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem tested8 : packed8.Tested :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    rowCells8_partD.less (by decide +kernel),
    cellOk8_partD.less (by decide +kernel),
    ((rest8_partA.join rest8_partB).join rest8_partC).less (by decide +kernel),
    deps8_partD.less (by decide +kernel)⟩

end Aggregate.Iop.Inner.Tables
