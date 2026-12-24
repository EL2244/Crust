import Aggregate.Inner.Proof.TablesBase.Size10RunA
import Aggregate.Inner.Proof.TablesBase.Size10RunB
import Aggregate.Inner.Proof.TablesBase.Size10RunC
import Aggregate.Inner.Proof.TablesBase.Size10RunD
import Aggregate.Inner.Proof.TablesBase.Size10RunE
import Aggregate.Inner.Proof.TablesBase.Size10RunF

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem tested10 : packed10.Tested :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    rowCells10_partE.less (by decide +kernel),
    (cellOk10_partD.join cellOk10_partE).less (by decide +kernel),
    (((rest10_partA.join rest10_partB).join rest10_partC).join rest10_partD).less (by decide +kernel),
    (deps10_partE.join deps10_partF).less (by decide +kernel)⟩

end Aggregate.Iop.Inner.Tables
