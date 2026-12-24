import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest8_3419 : allFrom (Packed.rest packed8) 3 3419 = true := by decide +kernel
theorem rest8_3427 : allFrom (Packed.rest packed8) 4 3427 = true := by decide +kernel
theorem rest8_3443 : allFrom (Packed.rest packed8) 4 3443 = true := by decide +kernel
theorem rest8_3459 : allFrom (Packed.rest packed8) 4 3459 = true := by decide +kernel
theorem rest8_3475 : allFrom (Packed.rest packed8) 4 3475 = true := by decide +kernel
theorem rest8_3491 : allFrom (Packed.rest packed8) 4 3491 = true := by decide +kernel
theorem rest8_3507 : allFrom (Packed.rest packed8) 4 3507 = true := by decide +kernel
theorem rest8_3523 : allFrom (Packed.rest packed8) 4 3523 = true := by decide +kernel
theorem rest8_3539 : allFrom (Packed.rest packed8) 5 3539 = true := by decide +kernel
theorem rest8_3571 : allFrom (Packed.rest packed8) 5 3571 = true := by decide +kernel

theorem rest8_partB : UpTo (Packed.rest packed8) 3419 3603 :=
  ((((((((((UpTo.start _ 3419).more
    rest8_3419).more
    rest8_3427).more
    rest8_3443).more
    rest8_3459).more
    rest8_3475).more
    rest8_3491).more
    rest8_3507).more
    rest8_3523).more
    rest8_3539).more
    rest8_3571

end Aggregate.Iop.Mod.Tables
