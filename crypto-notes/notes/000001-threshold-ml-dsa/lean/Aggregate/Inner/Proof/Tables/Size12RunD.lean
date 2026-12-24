import Aggregate.Inner.Proof.Tables.Wide
import Aggregate.Inner.Statement.Tables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner.Tables

theorem rest12_2788 : allFrom (Packed.rest packed12) 4 2788 = true := by decide +kernel
theorem rest12_2804 : allFrom (Packed.rest packed12) 4 2804 = true := by decide +kernel
theorem rest12_2820 : allFrom (Packed.rest packed12) 4 2820 = true := by decide +kernel
theorem rest12_2836 : allFrom (Packed.rest packed12) 4 2836 = true := by decide +kernel
theorem rest12_2852 : allFrom (Packed.rest packed12) 3 2852 = true := by decide +kernel
theorem rest12_2860 : allFrom (Packed.rest packed12) 3 2860 = true := by decide +kernel
theorem rest12_2868 : allFrom (Packed.rest packed12) 3 2868 = true := by decide +kernel
theorem rest12_2876 : allFrom (Packed.rest packed12) 3 2876 = true := by decide +kernel
theorem rest12_2884 : allFrom (Packed.rest packed12) 3 2884 = true := by decide +kernel
theorem rest12_2892 : allFrom (Packed.rest packed12) 3 2892 = true := by decide +kernel

theorem rest12_partD : UpTo (Packed.rest packed12) 2788 2900 :=
  ((((((((((UpTo.start _ 2788).more
    rest12_2788).more
    rest12_2804).more
    rest12_2820).more
    rest12_2836).more
    rest12_2852).more
    rest12_2860).more
    rest12_2868).more
    rest12_2876).more
    rest12_2884).more
    rest12_2892

end Aggregate.Iop.Mod.Tables
