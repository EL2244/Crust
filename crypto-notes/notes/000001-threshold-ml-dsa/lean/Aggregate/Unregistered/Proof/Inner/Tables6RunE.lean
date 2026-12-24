import Aggregate.Unregistered.Proof.Inner.PinClass
import Aggregate.Unregistered.Statement.Inner.Tables6

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem deps6_5376 : allFrom packed6.deps 8 5376 = true := by decide +kernel
theorem deps6_5632 : allFrom packed6.deps 11 5632 = true := by decide +kernel
theorem deps6_7680 : allFrom packed6.deps 9 7680 = true := by decide +kernel

theorem deps6_partE : UpTo packed6.deps 5376 8192 :=
  (((UpTo.start _ 5376).more
    deps6_5376).more
    deps6_5632).more
    deps6_7680

end Aggregate.Iop.Inner.Any.Pin
