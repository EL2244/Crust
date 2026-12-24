import Aggregate.Unregistered.Proof.Inner.PinClass
import Aggregate.Unregistered.Statement.Inner.Tables10

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem deps10_0 : allFrom packed10.deps 11 0 = true := by decide +kernel
theorem deps10_2048 : allFrom packed10.deps 11 2048 = true := by decide +kernel
theorem deps10_4096 : allFrom packed10.deps 11 4096 = true := by decide +kernel
theorem deps10_6144 : allFrom packed10.deps 11 6144 = true := by decide +kernel
theorem deps10_8192 : allFrom packed10.deps 11 8192 = true := by decide +kernel
theorem deps10_10240 : allFrom packed10.deps 11 10240 = true := by decide +kernel
theorem deps10_12288 : allFrom packed10.deps 11 12288 = true := by decide +kernel
theorem deps10_14336 : allFrom packed10.deps 11 14336 = true := by decide +kernel
theorem deps10_16384 : allFrom packed10.deps 11 16384 = true := by decide +kernel
theorem deps10_18432 : allFrom packed10.deps 11 18432 = true := by decide +kernel
theorem deps10_20480 : allFrom packed10.deps 8 20480 = true := by decide +kernel
theorem deps10_20736 : allFrom packed10.deps 8 20736 = true := by decide +kernel

theorem deps10_partE : UpTo packed10.deps 0 20992 :=
  ((((((((((((UpTo.start _ 0).more
    deps10_0).more
    deps10_2048).more
    deps10_4096).more
    deps10_6144).more
    deps10_8192).more
    deps10_10240).more
    deps10_12288).more
    deps10_14336).more
    deps10_16384).more
    deps10_18432).more
    deps10_20480).more
    deps10_20736

end Aggregate.Iop.Inner.Any.Pin
