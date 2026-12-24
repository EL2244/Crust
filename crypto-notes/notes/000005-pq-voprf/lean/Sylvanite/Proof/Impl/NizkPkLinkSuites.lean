import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.NizkPkLink
import Sylvanite.Proof.Impl.NizkPkSmall
import Sylvanite.Proof.Math.Protocol.Instances
/-! The side conditions of the key-proof link hold for every suite. -/
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]
namespace Sylvanite.Impl
open Nizk Suites

protected theorem _root_.Sylvanite.SuiteId.pkLinkOk (s : SuiteId) : PkLinkOk s.C s.key := by
  cases s <;> exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, fun _ => SuiteId.pkNoWrap _⟩

end Sylvanite.Impl
