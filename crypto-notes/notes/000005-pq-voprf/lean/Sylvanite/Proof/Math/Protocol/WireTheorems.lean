import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Proof.Math.Protocol.ByteTheorems
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-!
Lemmas for the byte-string theorems of each suite: the codec built from any constants, and each suite's codec, is well
formed.
-/
open ENNReal
namespace Sylvanite

theorem Consts.codec_ok {P : Params} (C : Consts P) (N wcl wpk) : (C.codec N wcl wpk).Ok where
  tag _ _ h := Subtype.ext (Subtype.ext h)
  input _ _ h := Subtype.ext h
  someTag := ⟨⟨⟨[], by decide⟩, fun _ => rfl⟩⟩
  main := C.hmain

namespace Suites
open Nizk Suite Consts Seeding

protected theorem _root_.Sylvanite.SuiteId.codec_ok (s : SuiteId) : s.codec.Ok := s.C.codec_ok ..

end Suites
end Sylvanite
