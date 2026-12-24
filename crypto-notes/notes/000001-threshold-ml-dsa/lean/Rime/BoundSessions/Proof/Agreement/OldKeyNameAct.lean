import Common.Tools.Prog
import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.KeyGeneration.Box
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type}
theorem verdict_via {Q : Type} {R : Q → Type} (c : Event) (hash : Bytes → Prog Q R Out) (e : (z : Q) → Prog Z V (R z)) (k l x m a b) :
    (verdict T c hash k l x m a b).via e = verdict T c (fun y => (hash y).via e) k l x m a b := rfl
end Rime.BoundSessions.Agreement.Keygen.NP
