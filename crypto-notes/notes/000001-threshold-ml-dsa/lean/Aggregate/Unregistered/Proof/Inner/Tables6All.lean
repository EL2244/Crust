import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Unregistered.Proof.Inner.Tables6RunA
import Aggregate.Unregistered.Proof.Inner.Tables6RunB
import Aggregate.Unregistered.Proof.Inner.Tables6RunC
import Aggregate.Unregistered.Proof.Inner.Tables6RunD
import Aggregate.Unregistered.Proof.Inner.Tables6RunE

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem tested6 : packed6.Tested :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    rowCells6_partD.less (by decide +kernel),
    cellOk6_partC.less (by decide +kernel),
    ((rest6_partA.join rest6_partB).join rest6_partC).less (by decide +kernel),
    (deps6_partD.join deps6_partE).less (by decide +kernel)⟩

end Aggregate.Iop.Inner.Any.Pin
