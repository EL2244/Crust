import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest10_21575 : allFrom packed10.rest 2 21575 = true := by decide +kernel
theorem rest10_21579 : allFrom packed10.rest 2 21579 = true := by decide +kernel
theorem rest10_21583 : allFrom packed10.rest 2 21583 = true := by decide +kernel
theorem rest10_21587 : allFrom packed10.rest 2 21587 = true := by decide +kernel
theorem rest10_21591 : allFrom packed10.rest 2 21591 = true := by decide +kernel
theorem rest10_21595 : allFrom packed10.rest 2 21595 = true := by decide +kernel
theorem rest10_21599 : allFrom packed10.rest 2 21599 = true := by decide +kernel
theorem rest10_21603 : allFrom packed10.rest 2 21603 = true := by decide +kernel
theorem rest10_21607 : allFrom packed10.rest 2 21607 = true := by decide +kernel
theorem rest10_21611 : allFrom packed10.rest 2 21611 = true := by decide +kernel
theorem rest10_21615 : allFrom packed10.rest 2 21615 = true := by decide +kernel
theorem rest10_21619 : allFrom packed10.rest 2 21619 = true := by decide +kernel
theorem rest10_21623 : allFrom packed10.rest 2 21623 = true := by decide +kernel
theorem rest10_21627 : allFrom packed10.rest 5 21627 = true := by decide +kernel
theorem rest10_21659 : allFrom packed10.rest 5 21659 = true := by decide +kernel
theorem rest10_21691 : allFrom packed10.rest 4 21691 = true := by decide +kernel
theorem rest10_21707 : allFrom packed10.rest 4 21707 = true := by decide +kernel

theorem rest10_partB : UpTo packed10.rest 21575 21723 :=
  (((((((((((((((((UpTo.start _ 21575).more
    rest10_21575).more
    rest10_21579).more
    rest10_21583).more
    rest10_21587).more
    rest10_21591).more
    rest10_21595).more
    rest10_21599).more
    rest10_21603).more
    rest10_21607).more
    rest10_21611).more
    rest10_21615).more
    rest10_21619).more
    rest10_21623).more
    rest10_21627).more
    rest10_21659).more
    rest10_21691).more
    rest10_21707

end Aggregate.Iop.Inner.Any.Pin
