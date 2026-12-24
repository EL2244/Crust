import Aggregate.Unregistered.Proof.Inner.PinClass
import Aggregate.Unregistered.Statement.Inner.Tables6

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rowCells6_4097 : allFrom packed6.rowCells 10 4097 = true := by decide +kernel
theorem rowCells6_5121 : allFrom packed6.rowCells 10 5121 = true := by decide +kernel
theorem deps6_0 : allFrom packed6.deps 11 0 = true := by decide +kernel
theorem deps6_2048 : allFrom packed6.deps 11 2048 = true := by decide +kernel
theorem deps6_4096 : allFrom packed6.deps 8 4096 = true := by decide +kernel
theorem deps6_4352 : allFrom packed6.deps 8 4352 = true := by decide +kernel
theorem deps6_4608 : allFrom packed6.deps 8 4608 = true := by decide +kernel
theorem deps6_4864 : allFrom packed6.deps 8 4864 = true := by decide +kernel
theorem deps6_5120 : allFrom packed6.deps 8 5120 = true := by decide +kernel

theorem rowCells6_partD : UpTo packed6.rowCells 4097 6145 :=
  ((UpTo.start _ 4097).more
    rowCells6_4097).more
    rowCells6_5121

theorem deps6_partD : UpTo packed6.deps 0 5376 :=
  (((((((UpTo.start _ 0).more
    deps6_0).more
    deps6_2048).more
    deps6_4096).more
    deps6_4352).more
    deps6_4608).more
    deps6_4864).more
    deps6_5120

end Aggregate.Iop.Inner.Any.Pin
