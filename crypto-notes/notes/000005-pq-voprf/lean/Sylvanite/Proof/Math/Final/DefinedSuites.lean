import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Final.DefinedRom
import Sylvanite.Proof.Math.Final.FinalSuites
import Sylvanite.Proof.Math.Live.EndTheorems
/-! `Data.Defined` for the suites. -/
namespace Sylvanite.Suites
open Final Nizk Consts
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.rates (s : SuiteId) : s.setting.Rates s.blindBits s.tagBits where
  uncut := Setting.uncut_of s.small
  yields := .of_faithful s.faithful (full_supported ..) (mem_coinsCl _ _ _)
  tries := s.blindTries32
  eps := rfl
  cp := show _ * s.cl.cp ≤ _ by cases s <;> decide +kernel
  key := s.setting.keyFail_closed (b := (1000 - s.keyRate)) s.keyRate_le (by cases s <;> rfl)
    (show _ * (s.key.cp + 1) ≤ _ by cases s <;> decide +kernel) s.keyTries256 rfl (by cases s <;> decide +kernel)
  blind := ⟨_, (s.blind le_rfl).1, pow_le_inv_two_pow (by cases s <;> decide +kernel)⟩
  tag := s.tagFails

protected theorem _root_.Sylvanite.SuiteId.specDefined (s : SuiteId) {Leak} (φ : ℕ → Leak) :
    s.D.Defined φ ((s.D.spec.mapLeak φ).play s.D.good Rom) s.numbers s.blindBits s.tagBits :=
  Setting.defined (T := s.setting) (setup := (s.setup ·)) (k := s.numbers) (s.secure φ)
    s.clientCores s.rates s.kdfApart s.serverCores.prime

end Sylvanite.Suites
