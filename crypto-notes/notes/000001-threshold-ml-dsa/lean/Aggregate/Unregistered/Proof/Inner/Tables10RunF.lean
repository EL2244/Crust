import Aggregate.Unregistered.Proof.Inner.PinClass
import Aggregate.Unregistered.Statement.Inner.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem deps10_20992 : allFrom packed10.deps 8 20992 = true := by decide +kernel
theorem deps10_21248 : allFrom packed10.deps 8 21248 = true := by decide +kernel
theorem deps10_21504 : allFrom packed10.deps 8 21504 = true := by decide +kernel
theorem deps10_21760 : allFrom packed10.deps 8 21760 = true := by decide +kernel
theorem deps10_22016 : allFrom packed10.deps 8 22016 = true := by decide +kernel
theorem deps10_22272 : allFrom packed10.deps 8 22272 = true := by decide +kernel
theorem deps10_22528 : allFrom packed10.deps 11 22528 = true := by decide +kernel
theorem deps10_24576 : allFrom packed10.deps 11 24576 = true := by decide +kernel
theorem deps10_26624 : allFrom packed10.deps 11 26624 = true := by decide +kernel

theorem deps10_partF : UpTo packed10.deps 20992 28672 :=
  (((((((((UpTo.start _ 20992).more
    deps10_20992).more
    deps10_21248).more
    deps10_21504).more
    deps10_21760).more
    deps10_22016).more
    deps10_22272).more
    deps10_22528).more
    deps10_24576).more
    deps10_26624

end Aggregate.Iop.Inner.Any.Pin
