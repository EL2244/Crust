import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest8_5363 : allFrom packed8.rest 4 5363 = true := by decide +kernel
theorem rest8_5379 : allFrom packed8.rest 5 5379 = true := by decide +kernel
theorem rest8_5411 : allFrom packed8.rest 6 5411 = true := by decide +kernel
theorem rest8_5475 : allFrom packed8.rest 6 5475 = true := by decide +kernel
theorem rest8_5539 : allFrom packed8.rest 6 5539 = true := by decide +kernel
theorem rest8_5603 : allFrom packed8.rest 7 5603 = true := by decide +kernel
theorem rest8_5731 : allFrom packed8.rest 6 5731 = true := by decide +kernel
theorem rest8_5795 : allFrom packed8.rest 5 5795 = true := by decide +kernel
theorem rest8_5827 : allFrom packed8.rest 4 5827 = true := by decide +kernel
theorem rest8_5843 : allFrom packed8.rest 3 5843 = true := by decide +kernel
theorem rest8_5851 : allFrom packed8.rest 2 5851 = true := by decide +kernel
theorem rest8_5855 : allFrom packed8.rest 1 5855 = true := by decide +kernel
theorem rest8_5857 : allFrom packed8.rest 0 5857 = true := by decide +kernel
theorem rest8_5858 : allFrom packed8.rest 0 5858 = true := by decide +kernel
theorem rest8_5859 : allFrom packed8.rest 0 5859 = true := by decide +kernel
theorem rest8_5860 : allFrom packed8.rest 5 5860 = true := by decide +kernel
theorem rest8_5892 : allFrom packed8.rest 4 5892 = true := by decide +kernel
theorem cellOk8_3328 : allFrom packed8.cellOk 11 3328 = true := by decide +kernel

theorem rest8_partC : UpTo packed8.rest 5363 5908 :=
  (((((((((((((((((UpTo.start _ 5363).more
    rest8_5363).more
    rest8_5379).more
    rest8_5411).more
    rest8_5475).more
    rest8_5539).more
    rest8_5603).more
    rest8_5731).more
    rest8_5795).more
    rest8_5827).more
    rest8_5843).more
    rest8_5851).more
    rest8_5855).more
    rest8_5857).more
    rest8_5858).more
    rest8_5859).more
    rest8_5860).more
    rest8_5892

theorem cellOk8_partC : UpTo packed8.cellOk 3328 5376 :=
  (UpTo.start _ 3328).more
    cellOk8_3328

end Aggregate.Iop.Inner.Any.Pin
