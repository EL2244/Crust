import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.QListSuites
/-! Steps towards the claims of Challenge/Traces.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.QPrfL Suites Nizk Quantum
set_option maxRecDepth 8000
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]

protected theorem _root_.Sylvanite.SuiteId.q_red_ops (s : SuiteId) (pk) (M : Reg Bytes) :
    (∀ {Leak} (f : ℕ → Leak), (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).Brisk (M := M) id (s.D.forger f)) ∧
    (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).Brisk (M := M) id s.D.forgerL :=
  s.brisk pk M

end Sylvanite.Headline
