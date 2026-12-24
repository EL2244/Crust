import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Final.Secure
/-! `SuiteId.D`: the data of each suite. -/
namespace Sylvanite.Suites
open Final Nizk Suite Consts
set_option maxRecDepth 8000

protected noncomputable def _root_.Sylvanite.SuiteId.D (s : SuiteId) : Data s.C (proofs s.C.hashes s.cl s.key) :=
  ⟨s.codec, s.priv.Good, s.bridge, (s.setup ·)⟩
end Sylvanite.Suites
