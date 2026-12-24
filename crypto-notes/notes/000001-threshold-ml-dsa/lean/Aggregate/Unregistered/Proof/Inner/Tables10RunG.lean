import Aggregate.Unregistered.Proof.Inner.PinClass
import Aggregate.Unregistered.Statement.Inner.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem deps10_28672 : allFrom packed10.deps 11 28672 = true := by decide +kernel
theorem deps10_30720 : allFrom packed10.deps 11 30720 = true := by decide +kernel

theorem deps10_partG : UpTo packed10.deps 28672 32768 :=
  ((UpTo.start _ 28672).more
    deps10_28672).more
    deps10_30720

end Aggregate.Iop.Inner.Any.Pin
