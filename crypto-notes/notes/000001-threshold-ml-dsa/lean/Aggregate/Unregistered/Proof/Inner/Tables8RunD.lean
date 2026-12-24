import Aggregate.Unregistered.Proof.Inner.PinClass
import Aggregate.Unregistered.Statement.Inner.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem cellOk8_5376 : allFrom packed8.cellOk 11 5376 = true := by decide +kernel
theorem cellOk8_7424 : allFrom packed8.cellOk 11 7424 = true := by decide +kernel
theorem cellOk8_9472 : allFrom packed8.cellOk 7 9472 = true := by decide +kernel
theorem rowCells8_4097 : allFrom packed8.rowCells 10 4097 = true := by decide +kernel
theorem rowCells8_5121 : allFrom packed8.rowCells 10 5121 = true := by decide +kernel
theorem deps8_0 : allFrom packed8.deps 11 0 = true := by decide +kernel
theorem deps8_2048 : allFrom packed8.deps 11 2048 = true := by decide +kernel
theorem deps8_4096 : allFrom packed8.deps 8 4096 = true := by decide +kernel
theorem deps8_4352 : allFrom packed8.deps 8 4352 = true := by decide +kernel
theorem deps8_4608 : allFrom packed8.deps 8 4608 = true := by decide +kernel

theorem cellOk8_partD : UpTo packed8.cellOk 5376 9600 :=
  (((UpTo.start _ 5376).more
    cellOk8_5376).more
    cellOk8_7424).more
    cellOk8_9472

theorem rowCells8_partD : UpTo packed8.rowCells 4097 6145 :=
  ((UpTo.start _ 4097).more
    rowCells8_4097).more
    rowCells8_5121

theorem deps8_partD : UpTo packed8.deps 0 4864 :=
  (((((UpTo.start _ 0).more
    deps8_0).more
    deps8_2048).more
    deps8_4096).more
    deps8_4352).more
    deps8_4608

end Aggregate.Iop.Inner.Any.Pin
