import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest8_3073 : allFrom packed8.rest 7 3073 = true := by decide +kernel
theorem rest8_3201 : allFrom packed8.rest 7 3201 = true := by decide +kernel
theorem rest8_3329 : allFrom packed8.rest 6 3329 = true := by decide +kernel
theorem rest8_3393 : allFrom packed8.rest 4 3393 = true := by decide +kernel
theorem rest8_3409 : allFrom packed8.rest 3 3409 = true := by decide +kernel
theorem rest8_3417 : allFrom packed8.rest 1 3417 = true := by decide +kernel
theorem rest8_3419 : allFrom packed8.rest 4 3419 = true := by decide +kernel
theorem rest8_3435 : allFrom packed8.rest 4 3435 = true := by decide +kernel
theorem rest8_3451 : allFrom packed8.rest 4 3451 = true := by decide +kernel
theorem rest8_3467 : allFrom packed8.rest 4 3467 = true := by decide +kernel
theorem rest8_3483 : allFrom packed8.rest 4 3483 = true := by decide +kernel

theorem rest8_partA : UpTo packed8.rest 3073 3499 :=
  (((((((((((UpTo.start _ 3073).more
    rest8_3073).more
    rest8_3201).more
    rest8_3329).more
    rest8_3393).more
    rest8_3409).more
    rest8_3417).more
    rest8_3419).more
    rest8_3435).more
    rest8_3451).more
    rest8_3467).more
    rest8_3483

end Aggregate.Iop.Inner.Tables
