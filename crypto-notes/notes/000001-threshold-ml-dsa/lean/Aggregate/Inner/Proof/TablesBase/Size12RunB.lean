import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest12_2226 : allFrom packed12.rest 8 2226 = true := by decide +kernel
theorem rest12_2482 : allFrom packed12.rest 7 2482 = true := by decide +kernel
theorem rest12_2610 : allFrom packed12.rest 6 2610 = true := by decide +kernel
theorem rest12_2674 : allFrom packed12.rest 4 2674 = true := by decide +kernel
theorem rest12_2690 : allFrom packed12.rest 4 2690 = true := by decide +kernel
theorem rest12_2706 : allFrom packed12.rest 4 2706 = true := by decide +kernel
theorem rest12_2722 : allFrom packed12.rest 4 2722 = true := by decide +kernel
theorem rest12_2738 : allFrom packed12.rest 4 2738 = true := by decide +kernel
theorem rest12_2754 : allFrom packed12.rest 4 2754 = true := by decide +kernel

theorem rest12_partB : UpTo packed12.rest 2226 2770 :=
  (((((((((UpTo.start _ 2226).more
    rest12_2226).more
    rest12_2482).more
    rest12_2610).more
    rest12_2674).more
    rest12_2690).more
    rest12_2706).more
    rest12_2722).more
    rest12_2738).more
    rest12_2754

end Aggregate.Iop.Inner.Tables
