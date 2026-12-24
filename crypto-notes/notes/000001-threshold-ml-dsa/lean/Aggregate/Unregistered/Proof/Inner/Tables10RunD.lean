import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest10_22443 : allFrom packed10.rest 6 22443 = true := by decide +kernel
theorem rest10_22507 : allFrom packed10.rest 4 22507 = true := by decide +kernel
theorem rest10_22523 : allFrom packed10.rest 3 22523 = true := by decide +kernel
theorem rest10_22531 : allFrom packed10.rest 2 22531 = true := by decide +kernel
theorem rest10_22535 : allFrom packed10.rest 1 22535 = true := by decide +kernel
theorem rest10_22537 : allFrom packed10.rest 0 22537 = true := by decide +kernel
theorem rest10_22538 : allFrom packed10.rest 0 22538 = true := by decide +kernel
theorem rest10_22539 : allFrom packed10.rest 0 22539 = true := by decide +kernel
theorem rest10_22540 : allFrom packed10.rest 0 22540 = true := by decide +kernel
theorem cellOk10_13312 : allFrom packed10.cellOk 11 13312 = true := by decide +kernel
theorem cellOk10_15360 : allFrom packed10.cellOk 11 15360 = true := by decide +kernel
theorem cellOk10_17408 : allFrom packed10.cellOk 11 17408 = true := by decide +kernel
theorem cellOk10_19456 : allFrom packed10.cellOk 10 19456 = true := by decide +kernel
theorem rowCells10_20481 : allFrom packed10.rowCells 10 20481 = true := by decide +kernel
theorem rowCells10_21505 : allFrom packed10.rowCells 10 21505 = true := by decide +kernel
theorem rowCells10_22529 : allFrom packed10.rowCells 4 22529 = true := by decide +kernel

theorem rest10_partD : UpTo packed10.rest 22443 22541 :=
  (((((((((UpTo.start _ 22443).more
    rest10_22443).more
    rest10_22507).more
    rest10_22523).more
    rest10_22531).more
    rest10_22535).more
    rest10_22537).more
    rest10_22538).more
    rest10_22539).more
    rest10_22540

theorem cellOk10_partD : UpTo packed10.cellOk 13312 20480 :=
  ((((UpTo.start _ 13312).more
    cellOk10_13312).more
    cellOk10_15360).more
    cellOk10_17408).more
    cellOk10_19456

theorem rowCells10_partD : UpTo packed10.rowCells 20481 22545 :=
  (((UpTo.start _ 20481).more
    rowCells10_20481).more
    rowCells10_21505).more
    rowCells10_22529

end Aggregate.Iop.Inner.Any.Pin
