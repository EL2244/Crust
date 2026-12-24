import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest12_2978 : allFrom packed12.rest 3 2978 = true := by decide +kernel
theorem rest12_2986 : allFrom packed12.rest 3 2986 = true := by decide +kernel
theorem rest12_2994 : allFrom packed12.rest 3 2994 = true := by decide +kernel
theorem rest12_3002 : allFrom packed12.rest 3 3002 = true := by decide +kernel
theorem rest12_3010 : allFrom packed12.rest 3 3010 = true := by decide +kernel
theorem rest12_3018 : allFrom packed12.rest 5 3018 = true := by decide +kernel
theorem rest12_3050 : allFrom packed12.rest 5 3050 = true := by decide +kernel
theorem rest12_3082 : allFrom packed12.rest 4 3082 = true := by decide +kernel
theorem rest12_3098 : allFrom packed12.rest 4 3098 = true := by decide +kernel
theorem rest12_3114 : allFrom packed12.rest 4 3114 = true := by decide +kernel
theorem rest12_3130 : allFrom packed12.rest 4 3130 = true := by decide +kernel

theorem rest12_partE : UpTo packed12.rest 2978 3146 :=
  (((((((((((UpTo.start _ 2978).more
    rest12_2978).more
    rest12_2986).more
    rest12_2994).more
    rest12_3002).more
    rest12_3010).more
    rest12_3018).more
    rest12_3050).more
    rest12_3082).more
    rest12_3098).more
    rest12_3114).more
    rest12_3130

end Aggregate.Iop.Inner.Tables
