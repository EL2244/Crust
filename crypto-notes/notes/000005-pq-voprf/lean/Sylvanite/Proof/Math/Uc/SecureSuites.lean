import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.Secure
import Sylvanite.Proof.Math.Uc.BindSuites
/-! The simulation claims for the suites. -/
namespace Sylvanite.Suites
open Final Uc
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.oneInput (s : SuiteId) (ht : s.tagged) : s.P.nMain = 1 := by
  cases s <;> first | exact absurd ht (by decide) | rfl

protected theorem _root_.Sylvanite.SuiteId.supplies (s : SuiteId) : Supplies s.setting (s.setup ·) s.numbers :=
  ⟨s.std, by cases s <;> decide +kernel, by cases s <;> decide, s.ucClientCores, s.ucBind s.lowers_lazy fun _ => rfl,
    s.entropy _, s.lazy_secure⟩

protected theorem _root_.Sylvanite.SuiteId.simulates (s : SuiteId) (h₁ : s.P.nMain = 1) {Leak} (f : ℕ → Leak) : s.D.Simulates f
    (fun lim E => Uc.real (s.D.spec.mapLeak f) lim E true) s.numbers :=
  s.supplies.simulates h₁ f

protected theorem _root_.Sylvanite.SuiteId.simulatesVerifiable (s : SuiteId) (hv : s.verifiable) {Leak} (f : ℕ → Leak) : s.D.SimulatesVerifiable f
    (fun lim E => Uc.real (s.D.spec.mapLeak f) lim E true) s.numbers :=
  s.supplies.simulatesVerifiable (s.devCore hv) f

end Sylvanite.Suites
