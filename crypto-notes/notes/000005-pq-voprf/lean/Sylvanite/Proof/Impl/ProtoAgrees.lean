import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.ProtoDefs
import Sylvanite.Proof.Math.Protocol.Instances
/-! The constants of suites.rs and params_prf.rs are those of the specification's suites. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Suites

set_option maxRecDepth 4000 in
protected theorem _root_.Sylvanite.SuiteId.agrees (s : SuiteId) : Agrees s.rust s.C := by
  constructor
  case samplers => cases s; exacts [Sample.P192T_samplers.1, Sample.V192_samplers.1, Sample.V192T_samplers.1, Sample.B192_samplers.1]
  case k2Fit => rw [Neg.l1, s.t_l1]; cases s <;> decide +kernel
  all_goals cases s <;> decide +kernel

end Sylvanite.Impl
