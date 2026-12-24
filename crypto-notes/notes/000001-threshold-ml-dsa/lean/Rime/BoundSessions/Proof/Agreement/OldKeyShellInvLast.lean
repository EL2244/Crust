import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.KeyGeneration.ShellInvEval
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}
theorem still_verdict {Q : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out} (_ : ∀ y, NoDraw (hash y)) (c k l ctx M a b) :
    NoDraw (verdict T c hash k l ctx M a b) := trivial
end Rime.BoundSessions.Agreement.Keygen.Shell
