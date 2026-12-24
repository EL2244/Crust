import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Protocol.Theorems
import Sylvanite.Spec.Math.Protocol.Bytes.WireOmu
/-! The encodings of each suite, for an adversary that sends and receives only byte strings. -/
open ENNReal
namespace Sylvanite

namespace Suites
open Nizk Suite Consts Seeding

/-- The encodings of SPEC 9. -/
protected noncomputable def _root_.Sylvanite.SuiteId.codec (s : SuiteId) : s.suite.Codec := s.C.codec _
  (s.C.clCodec s.cl).words (s.C.pkCodec s.key).words

end Suites
end Sylvanite
