import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Final.SecureSuites
import Sylvanite.Proof.Math.Final.Secure
/-! The numbers, the server cores and the verifiability claim for each suite. -/
namespace Sylvanite.Suites
open Final Nizk Suite Consts
set_option maxRecDepth 8000

protected noncomputable def _root_.Sylvanite.SuiteId.numbers (s : SuiteId) : Numbers := ⟨s.nums.loss, s.simBits, s.e⟩

protected theorem _root_.Sylvanite.SuiteId.serverCores (s : SuiteId) : s.setting.ServerCores (s.setup ·) s.numbers.K where
  kdf := s.kdfApart
  prime := by cases s <;> decide +kernel
  tries := (by cases s <;> rfl)
  cv := show s.cl.cv + 1 ≤ 2 ^ 9 by cases s <;> decide +kernel
  last := s.lastCosts
  eta := s.C.eta_law _ (by cases s <;> decide +kernel)
  fixed _ _ := rfl
  one A _ qE qV _ b h := by
    have := s.one b h Data.emptyTag
    rw [← s.hard] at this
    exact ⟨this.1, this.2.mono (le_of_eq (by rw [s.points_eq]; ring))⟩

protected theorem _root_.Sylvanite.SuiteId.verifiable' (s : SuiteId) (hv : s.verifiable) {Leak} (f : ℕ → Leak) :
    s.D.Verifiable f ((s.D.spec.mapLeak f).play s.D.good Rom) s.numbers :=
  Setting.verifiable (setup := (s.setup ·)) (k := s.numbers) s.clientCores (s.devBits hv) f

end Sylvanite.Suites
