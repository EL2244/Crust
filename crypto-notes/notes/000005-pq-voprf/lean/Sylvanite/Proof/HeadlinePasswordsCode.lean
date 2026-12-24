import Sylvanite.Spec.Suite
import Sylvanite.Spec.Forms.PasswordsCode
import Sylvanite.Proof.HeadlinePasswords
import Sylvanite.Proof.Math.Uc.QRMain
import Sylvanite.Proof.Math.Leak.QAimOps
import Sylvanite.Proof.Math.Quantum.ListSuites
import Sylvanite.Proof.Math.Passwords.InstUses
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Proof.Impl.Pw.Shim
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable (g : Given) (M : Reg Final.Bytes)

/-- A key that a client kept loads as the one that it validated. The games load keys with their proof. -/
theorem pw_code_restarts (s : SuiteId) : Restarts (g.on s) := restarts _ s.reloads

/-- In a suite with tags the code finds a shape for every honest key, verifiable if the suite is. Without one no call
would start. -/
theorem pw_code_shapes (s : SuiteId) (ht : s.tagged) (h : g.Shipped s.rust.id) (sk) :
    ∃ x, (g.on s).shapes (s.D.spec.ref sk) = some x ∧ x.verifiable = s.verifiable :=
  (s.honestShape ht h _).imp fun _ h => ⟨h.1, h.2.1⟩

end Sylvanite.Headline
