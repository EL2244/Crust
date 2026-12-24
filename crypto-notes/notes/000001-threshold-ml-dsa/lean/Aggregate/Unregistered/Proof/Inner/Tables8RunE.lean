import Aggregate.Unregistered.Proof.Inner.PinClass
import Aggregate.Unregistered.Statement.Inner.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem deps8_4864 : allFrom packed8.deps 8 4864 = true := by decide +kernel
theorem deps8_5120 : allFrom packed8.deps 8 5120 = true := by decide +kernel
theorem deps8_5376 : allFrom packed8.deps 8 5376 = true := by decide +kernel
theorem deps8_5632 : allFrom packed8.deps 8 5632 = true := by decide +kernel
theorem deps8_5888 : allFrom packed8.deps 11 5888 = true := by decide +kernel
theorem deps8_7936 : allFrom packed8.deps 11 7936 = true := by decide +kernel
theorem deps8_9984 : allFrom packed8.deps 11 9984 = true := by decide +kernel
theorem deps8_12032 : allFrom packed8.deps 11 12032 = true := by decide +kernel
theorem deps8_14080 : allFrom packed8.deps 11 14080 = true := by decide +kernel
theorem deps8_16128 : allFrom packed8.deps 8 16128 = true := by decide +kernel

theorem deps8_partE : UpTo packed8.deps 4864 16384 :=
  ((((((((((UpTo.start _ 4864).more
    deps8_4864).more
    deps8_5120).more
    deps8_5376).more
    deps8_5632).more
    deps8_5888).more
    deps8_7936).more
    deps8_9984).more
    deps8_12032).more
    deps8_14080).more
    deps8_16128

end Aggregate.Iop.Inner.Any.Pin
