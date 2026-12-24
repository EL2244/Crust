import Common.Tools.Prog
import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.Oracle.Lifted.Base
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type}
theorem verdict_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (c : Event) (hash : Bytes → Prog Z V Out) (k l a b d e) :
    (verdict T c hash k l a b d e).via r = verdict T c (fun y => (hash y).via r) k l a b d e := rfl
end Rime.BoundSessions.Agreement.Keygen.Kem
