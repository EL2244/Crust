import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest8_3073 : allFrom (Packed.rest packed8) 4 3073 = true := by decide +kernel
theorem rest8_3089 : allFrom (Packed.rest packed8) 4 3089 = true := by decide +kernel
theorem rest8_3105 : allFrom (Packed.rest packed8) 6 3105 = true := by decide +kernel
theorem rest8_3169 : allFrom (Packed.rest packed8) 6 3169 = true := by decide +kernel
theorem rest8_3233 : allFrom (Packed.rest packed8) 6 3233 = true := by decide +kernel
theorem rest8_3297 : allFrom (Packed.rest packed8) 6 3297 = true := by decide +kernel
theorem rest8_3361 : allFrom (Packed.rest packed8) 5 3361 = true := by decide +kernel
theorem rest8_3393 : allFrom (Packed.rest packed8) 4 3393 = true := by decide +kernel
theorem rest8_3409 : allFrom (Packed.rest packed8) 3 3409 = true := by decide +kernel
theorem rest8_3417 : allFrom (Packed.rest packed8) 1 3417 = true := by decide +kernel

theorem rest8_partA : UpTo (Packed.rest packed8) 3073 3419 :=
  ((((((((((UpTo.start _ 3073).more
    rest8_3073).more
    rest8_3089).more
    rest8_3105).more
    rest8_3169).more
    rest8_3233).more
    rest8_3297).more
    rest8_3361).more
    rest8_3393).more
    rest8_3409).more
    rest8_3417

end Aggregate.Iop.Mod.Tables
