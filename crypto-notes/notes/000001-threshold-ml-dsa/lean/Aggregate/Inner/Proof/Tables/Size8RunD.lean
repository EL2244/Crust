import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest8_3691 : allFrom (Packed.rest packed8) 3 3691 = true := by decide +kernel
theorem rest8_3699 : allFrom (Packed.rest packed8) 3 3699 = true := by decide +kernel
theorem rest8_3707 : allFrom (Packed.rest packed8) 3 3707 = true := by decide +kernel
theorem rest8_3715 : allFrom (Packed.rest packed8) 3 3715 = true := by decide +kernel
theorem rest8_3723 : allFrom (Packed.rest packed8) 3 3723 = true := by decide +kernel
theorem rest8_3731 : allFrom (Packed.rest packed8) 3 3731 = true := by decide +kernel
theorem rest8_3739 : allFrom (Packed.rest packed8) 3 3739 = true := by decide +kernel
theorem rest8_3747 : allFrom (Packed.rest packed8) 4 3747 = true := by decide +kernel
theorem rest8_3763 : allFrom (Packed.rest packed8) 4 3763 = true := by decide +kernel
theorem rest8_3779 : allFrom (Packed.rest packed8) 4 3779 = true := by decide +kernel

theorem rest8_partD : UpTo (Packed.rest packed8) 3691 3795 :=
  ((((((((((UpTo.start _ 3691).more
    rest8_3691).more
    rest8_3699).more
    rest8_3707).more
    rest8_3715).more
    rest8_3723).more
    rest8_3731).more
    rest8_3739).more
    rest8_3747).more
    rest8_3763).more
    rest8_3779

end Aggregate.Iop.Mod.Tables
