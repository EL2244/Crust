import Sylvanite.Spec.Math.Protocol.Suites
/-! The four suites meet `NoWrap`. -/
namespace Sylvanite.Suites
open PrimeCert

theorem P192T_noWrap : P192T.NoWrap where
  scaled := by decide +kernel
  phase := by decide +kernel
  tag := fun _ => by
    rw [show Neg.nsq P192T.t = _ from nsq_t256]; decide +kernel

theorem V192_noWrap : V192.NoWrap where
  scaled := by decide +kernel
  phase := by decide +kernel
  tag := fun h => absurd rfl h

theorem V192T_noWrap : V192T.NoWrap where
  scaled := by decide +kernel
  phase := by decide +kernel
  tag := fun _ => by
    rw [show Neg.nsq V192T.t = _ from nsq_t64]; decide +kernel

theorem B192_noWrap : B192.NoWrap where
  scaled := by decide +kernel
  phase := by decide +kernel
  tag := fun h => absurd rfl h

end Sylvanite.Suites
