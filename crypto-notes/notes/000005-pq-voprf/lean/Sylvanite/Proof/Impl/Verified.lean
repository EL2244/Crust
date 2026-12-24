import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.ProtoAll
import Sylvanite.Proof.Impl.NizkLink
/-! The verdict for the suites. -/
open sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Suites Nizk

protected theorem _root_.Sylvanite.SuiteId.verified (s : SuiteId) : Verified s.rust s.C s.fits s.proofFits :=
  verified_of s.new s.link s.clOk s.keyOk s.noWrap s.bounded

end Sylvanite.Impl
