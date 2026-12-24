import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.NizkLinkCodec
import Sylvanite.Proof.Math.Protocol.Instances
/-! Proof lengths and coin counts of each suite. -/
namespace Sylvanite.Impl
open Nizk Consts Suites

protected theorem _root_.Sylvanite.SuiteId.clSize (s : SuiteId) : clWords s.cl ≤ 2 ^ 20 ∧ s.cl.nCoins * 256 ≤ 17 * s.C.B := by
  cases s <;> decide +kernel

end Sylvanite.Impl
