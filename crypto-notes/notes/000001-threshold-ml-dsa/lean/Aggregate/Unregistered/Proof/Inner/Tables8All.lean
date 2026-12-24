import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Unregistered.Proof.Inner.Tables8RunA
import Aggregate.Unregistered.Proof.Inner.Tables8RunB
import Aggregate.Unregistered.Proof.Inner.Tables8RunC
import Aggregate.Unregistered.Proof.Inner.Tables8RunD
import Aggregate.Unregistered.Proof.Inner.Tables8RunE

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem tested8 : packed8.Tested :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    rowCells8_partD.less (by decide +kernel),
    (cellOk8_partC.join cellOk8_partD).less (by decide +kernel),
    ((rest8_partA.join rest8_partB).join rest8_partC).less (by decide +kernel),
    (deps8_partD.join deps8_partE).less (by decide +kernel)⟩

end Aggregate.Iop.Inner.Any.Pin
