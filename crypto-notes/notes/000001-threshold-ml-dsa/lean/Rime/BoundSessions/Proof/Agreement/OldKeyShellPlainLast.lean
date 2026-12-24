import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G}
theorem eval_verdict {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {h : Bytes → Prog Z V Out}
    {h' : Bytes → Prog Z' V' Out} (_ : ∀ y, Hop.eval g (h y) = Hop.eval g' (h' y)) (c k l ctx M a b) :
    Hop.eval g (verdict T c h k l ctx M a b) = Hop.eval g' (verdict T c h' k l ctx M a b) := rfl
end Rime.BoundSessions.Agreement.Keygen.Shell.Pl
