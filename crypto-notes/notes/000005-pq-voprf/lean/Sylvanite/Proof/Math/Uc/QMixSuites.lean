import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.QMixMain
import Sylvanite.Proof.Math.Quantum.PrfSuites
import Sylvanite.Proof.Math.Live.EndTheorems
/-! For each suite, the simulator of its client configuration hides its view, and `MixHyp` holds for tagged suites. -/
open ENNReal
namespace Sylvanite.Suites
open Final Final.Uc Quantum Nizk Uc.QF
set_option maxRecDepth 8000

open Privacy in
/-- For each suite, the simulator of its client configuration hides the client's view, with error `1 / 2 ^ s.viewBits`. -/
protected theorem _root_.Sylvanite.SuiteId.views (s : SuiteId) : s.suite.ViewHides (s.clOk.sim (H := s.C.hashes)) s.priv.Good (1 / 2 ^ s.viewBits) := by
  cases s
  exacts [let ⟨_, _, e, h, _⟩ := privacy_P192T; h.mono (le_self_add.trans e),
    let ⟨_, _, e, h, _⟩ := privacy_V192; h.mono (le_self_add.trans e),
    let ⟨_, _, e, h, _⟩ := privacy_V192T; h.mono (le_self_add.trans e),
    let ⟨_, _, e, h, _⟩ := privacy_B192; h.mono (le_self_add.trans e)]

protected theorem _root_.Sylvanite.SuiteId.mixHyp (s : SuiteId) (ht : s.tagged) : MixHyp s.setting s.clOk s.simBits :=
  ⟨s.keysFirst ht, ⟨_, s.oneClose ht, by cases s <;> decide⟩, ⟨_, by gcongr; exacts [one_le_two, by cases s <;> decide], s.views⟩,
    s.lowers, s.codec_inj, s.foreign_hop ht _ _, by cases s <;> decide +kernel⟩

end Sylvanite.Suites
