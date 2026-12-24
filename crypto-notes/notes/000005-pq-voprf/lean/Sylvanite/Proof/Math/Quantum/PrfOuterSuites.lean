import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.PrfOuterClosed
import Sylvanite.Proof.Math.Quantum.KdfSuites
/-! The outer steps for the suites. -/
namespace Sylvanite.Suites
open Final
protected theorem _root_.Sylvanite.SuiteId.outer (s : SuiteId) {b} (h : s.setting.QClientCores b) : s.setting.Outer b :=
  ⟨h, s.lastCosts, s.q_kdfCore, by cases s <;> decide +kernel⟩
end Sylvanite.Suites
