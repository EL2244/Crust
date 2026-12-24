import Aggregate.Inner.Proof.TablesBase.Wide
import Aggregate.Inner.Statement.RingTables12

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Tables

theorem rest12_2882 : allFrom packed12.rest 3 2882 = true := by decide +kernel
theorem rest12_2890 : allFrom packed12.rest 3 2890 = true := by decide +kernel
theorem rest12_2898 : allFrom packed12.rest 3 2898 = true := by decide +kernel
theorem rest12_2906 : allFrom packed12.rest 4 2906 = true := by decide +kernel
theorem rest12_2922 : allFrom packed12.rest 3 2922 = true := by decide +kernel
theorem rest12_2930 : allFrom packed12.rest 3 2930 = true := by decide +kernel
theorem rest12_2938 : allFrom packed12.rest 3 2938 = true := by decide +kernel
theorem rest12_2946 : allFrom packed12.rest 3 2946 = true := by decide +kernel
theorem rest12_2954 : allFrom packed12.rest 3 2954 = true := by decide +kernel
theorem rest12_2962 : allFrom packed12.rest 4 2962 = true := by decide +kernel

theorem rest12_partD : UpTo packed12.rest 2882 2978 :=
  ((((((((((UpTo.start _ 2882).more
    rest12_2882).more
    rest12_2890).more
    rest12_2898).more
    rest12_2906).more
    rest12_2922).more
    rest12_2930).more
    rest12_2938).more
    rest12_2946).more
    rest12_2954).more
    rest12_2962

end Aggregate.Iop.Inner.Tables
