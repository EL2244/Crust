import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest12_2770 : allFrom packed12.rest 4 2770 = true := by decide +kernel
theorem rest12_2786 : allFrom packed12.rest 4 2786 = true := by decide +kernel
theorem rest12_2802 : allFrom packed12.rest 4 2802 = true := by decide +kernel
theorem rest12_2818 : allFrom packed12.rest 4 2818 = true := by decide +kernel
theorem rest12_2834 : allFrom packed12.rest 4 2834 = true := by decide +kernel
theorem rest12_2850 : allFrom packed12.rest 3 2850 = true := by decide +kernel
theorem rest12_2858 : allFrom packed12.rest 3 2858 = true := by decide +kernel
theorem rest12_2866 : allFrom packed12.rest 3 2866 = true := by decide +kernel
theorem rest12_2874 : allFrom packed12.rest 3 2874 = true := by decide +kernel

theorem rest12_partC : UpTo packed12.rest 2770 2882 :=
  (((((((((UpTo.start _ 2770).more
    rest12_2770).more
    rest12_2786).more
    rest12_2802).more
    rest12_2818).more
    rest12_2834).more
    rest12_2850).more
    rest12_2858).more
    rest12_2866).more
    rest12_2874

end Aggregate.Iop.Inner.Tables
