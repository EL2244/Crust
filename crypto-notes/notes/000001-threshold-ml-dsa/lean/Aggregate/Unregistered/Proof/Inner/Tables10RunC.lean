import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest10_21723 : allFrom packed10.rest 4 21723 = true := by decide +kernel
theorem rest10_21739 : allFrom packed10.rest 4 21739 = true := by decide +kernel
theorem rest10_21755 : allFrom packed10.rest 4 21755 = true := by decide +kernel
theorem rest10_21771 : allFrom packed10.rest 4 21771 = true := by decide +kernel
theorem rest10_21787 : allFrom packed10.rest 4 21787 = true := by decide +kernel
theorem rest10_21803 : allFrom packed10.rest 4 21803 = true := by decide +kernel
theorem rest10_21819 : allFrom packed10.rest 5 21819 = true := by decide +kernel
theorem rest10_21851 : allFrom packed10.rest 5 21851 = true := by decide +kernel
theorem rest10_21883 : allFrom packed10.rest 5 21883 = true := by decide +kernel
theorem rest10_21915 : allFrom packed10.rest 4 21915 = true := by decide +kernel
theorem rest10_21931 : allFrom packed10.rest 7 21931 = true := by decide +kernel
theorem rest10_22059 : allFrom packed10.rest 7 22059 = true := by decide +kernel
theorem rest10_22187 : allFrom packed10.rest 7 22187 = true := by decide +kernel
theorem rest10_22315 : allFrom packed10.rest 7 22315 = true := by decide +kernel

theorem rest10_partC : UpTo packed10.rest 21723 22443 :=
  ((((((((((((((UpTo.start _ 21723).more
    rest10_21723).more
    rest10_21739).more
    rest10_21755).more
    rest10_21771).more
    rest10_21787).more
    rest10_21803).more
    rest10_21819).more
    rest10_21851).more
    rest10_21883).more
    rest10_21915).more
    rest10_21931).more
    rest10_22059).more
    rest10_22187).more
    rest10_22315

end Aggregate.Iop.Inner.Any.Pin
