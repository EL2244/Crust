import Aggregate.Inner.Proof.TablesBase.Class
import Aggregate.Unregistered.Proof.Inner.Tables10RunA
import Aggregate.Unregistered.Proof.Inner.Tables10RunB
import Aggregate.Unregistered.Proof.Inner.Tables10RunC
import Aggregate.Unregistered.Proof.Inner.Tables10RunD
import Aggregate.Unregistered.Proof.Inner.Tables10RunE
import Aggregate.Unregistered.Proof.Inner.Tables10RunF
import Aggregate.Unregistered.Proof.Inner.Tables10RunG

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem tested10 : packed10.Tested :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    rowCells10_partD.less (by decide +kernel),
    cellOk10_partD.less (by decide +kernel),
    (((rest10_partA.join rest10_partB).join rest10_partC).join rest10_partD).less (by decide +kernel),
    ((deps10_partE.join deps10_partF).join deps10_partG).less (by decide +kernel)⟩

end Aggregate.Iop.Inner.Any.Pin
