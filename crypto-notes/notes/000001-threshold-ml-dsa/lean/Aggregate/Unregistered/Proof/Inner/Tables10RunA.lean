import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest10_20481 : allFrom packed10.rest 7 20481 = true := by decide +kernel
theorem rest10_20609 : allFrom packed10.rest 7 20609 = true := by decide +kernel
theorem rest10_20737 : allFrom packed10.rest 5 20737 = true := by decide +kernel
theorem rest10_20769 : allFrom packed10.rest 7 20769 = true := by decide +kernel
theorem rest10_20897 : allFrom packed10.rest 7 20897 = true := by decide +kernel
theorem rest10_21025 : allFrom packed10.rest 6 21025 = true := by decide +kernel
theorem rest10_21089 : allFrom packed10.rest 4 21089 = true := by decide +kernel
theorem rest10_21105 : allFrom packed10.rest 3 21105 = true := by decide +kernel
theorem rest10_21113 : allFrom packed10.rest 2 21113 = true := by decide +kernel
theorem rest10_21117 : allFrom packed10.rest 0 21117 = true := by decide +kernel
theorem rest10_21118 : allFrom packed10.rest 0 21118 = true := by decide +kernel
theorem rest10_21119 : allFrom packed10.rest 7 21119 = true := by decide +kernel
theorem rest10_21247 : allFrom packed10.rest 6 21247 = true := by decide +kernel
theorem rest10_21311 : allFrom packed10.rest 5 21311 = true := by decide +kernel
theorem rest10_21343 : allFrom packed10.rest 6 21343 = true := by decide +kernel
theorem rest10_21407 : allFrom packed10.rest 7 21407 = true := by decide +kernel
theorem rest10_21535 : allFrom packed10.rest 5 21535 = true := by decide +kernel
theorem rest10_21567 : allFrom packed10.rest 3 21567 = true := by decide +kernel

theorem rest10_partA : UpTo packed10.rest 20481 21575 :=
  ((((((((((((((((((UpTo.start _ 20481).more
    rest10_20481).more
    rest10_20609).more
    rest10_20737).more
    rest10_20769).more
    rest10_20897).more
    rest10_21025).more
    rest10_21089).more
    rest10_21105).more
    rest10_21113).more
    rest10_21117).more
    rest10_21118).more
    rest10_21119).more
    rest10_21247).more
    rest10_21311).more
    rest10_21343).more
    rest10_21407).more
    rest10_21535).more
    rest10_21567

end Aggregate.Iop.Inner.Any.Pin
