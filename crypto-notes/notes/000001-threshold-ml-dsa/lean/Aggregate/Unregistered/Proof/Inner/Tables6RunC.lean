import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables6

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest6_5355 : allFrom packed6.rest 6 5355 = true := by decide +kernel
theorem rest6_5419 : allFrom packed6.rest 6 5419 = true := by decide +kernel
theorem rest6_5483 : allFrom packed6.rest 7 5483 = true := by decide +kernel
theorem rest6_5611 : allFrom packed6.rest 6 5611 = true := by decide +kernel
theorem rest6_5675 : allFrom packed6.rest 5 5675 = true := by decide +kernel
theorem rest6_5707 : allFrom packed6.rest 4 5707 = true := by decide +kernel
theorem rest6_5723 : allFrom packed6.rest 2 5723 = true := by decide +kernel
theorem rest6_5727 : allFrom packed6.rest 1 5727 = true := by decide +kernel
theorem rest6_5729 : allFrom packed6.rest 0 5729 = true := by decide +kernel
theorem rest6_5730 : allFrom packed6.rest 0 5730 = true := by decide +kernel
theorem rest6_5731 : allFrom packed6.rest 0 5731 = true := by decide +kernel
theorem rest6_5732 : allFrom packed6.rest 2 5732 = true := by decide +kernel
theorem cellOk6_832 : allFrom packed6.cellOk 11 832 = true := by decide +kernel
theorem cellOk6_2880 : allFrom packed6.cellOk 11 2880 = true := by decide +kernel
theorem cellOk6_4928 : allFrom packed6.cellOk 11 4928 = true := by decide +kernel

theorem rest6_partC : UpTo packed6.rest 5355 5736 :=
  ((((((((((((UpTo.start _ 5355).more
    rest6_5355).more
    rest6_5419).more
    rest6_5483).more
    rest6_5611).more
    rest6_5675).more
    rest6_5707).more
    rest6_5723).more
    rest6_5727).more
    rest6_5729).more
    rest6_5730).more
    rest6_5731).more
    rest6_5732

theorem cellOk6_partC : UpTo packed6.cellOk 832 6976 :=
  (((UpTo.start _ 832).more
    cellOk6_832).more
    cellOk6_2880).more
    cellOk6_4928

end Aggregate.Iop.Inner.Any.Pin
