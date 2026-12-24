import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.SecureSuites
import Sylvanite.Proof.Math.Leak.QSecure
/-! Steps towards the claims of Challenge/Traces.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Nizk Quantum
set_option maxRecDepth 8000

/-- In a verifiable suite the parties that leak return what those of Headline.lean return (`SameResults`), which is
what Spec/WireGames prescribes (`Plain`). -/
protected theorem _root_.Sylvanite.SuiteId.leak_results (s : SuiteId) (hv : s.verifiable) :
    Leak.SameResults (Leak.parties s.shows s.codec) (attempts s.codec) ∧
      s.setting.Plain (Leak.parties s.shows s.setting.W) :=
  ⟨Leak.parties_results (shows_ok ..) _, s.setting.plain_leak (shows_ok ..)⟩

protected theorem _root_.Sylvanite.SuiteId.leakSpec (s : SuiteId) : s.D.SecureL (s.D.specL.play s.D.good Rom)
    s.traced := s.secureL.1
protected theorem _root_.Sylvanite.SuiteId.leak_verifiable (s : SuiteId) (hv : s.verifiable) : s.D.VerifiableL (s.D.specL.play s.D.good Rom)
    s.traced ∧ s.D.LazyVerifiableL s.traced := (s.verifiableL hv)

protected theorem _root_.Sylvanite.SuiteId.q_leak_verifiable (s : SuiteId) (hv : s.verifiable) (M) : s.D.QVerifiableL (s.D.specL.play s.D.good (Qrom M))
    s.qtraced 12 :=
  s.D.qverifiableL (T := s.setting) (setup := (s.setup ·)) rfl
    (n := s.qtraced) (s.qLeakCores (by cases s <;> first | exact absurd hv (by decide) | decide +kernel)) (s.qDevBitsL hv)

protected theorem _root_.Sylvanite.SuiteId.q_leak_private (s : SuiteId) (M) : s.D.QPrivateL (s.D.specL.play s.D.good (Qrom M))
    s.qtraced 12 :=
  s.D.qprivateL (T := s.setting) (setup := (s.setup ·)) rfl
    (n := s.qtraced) (s.qLeakCores (by cases s <;> decide +kernel))

end Sylvanite.Headline
