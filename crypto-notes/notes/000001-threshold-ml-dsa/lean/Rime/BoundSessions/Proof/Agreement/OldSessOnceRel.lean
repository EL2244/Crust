import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.OpenSessions.OnceRel
namespace Rime.BoundSessions.Agreement.Sess
export Rime.Sess (pointOf_via)
end Rime.BoundSessions.Agreement.Sess
noncomputable section
namespace Rime.BoundSessions.Agreement.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {Q Q' α β ι : Type} {R : Q → Type}
variable (f : Bytes → Prog Q R Out)
theorem verdict_via {G : Setting} (T : Signer G) (c k l ctx M' y y') :
    verdict T c f k l ctx M' y y' = (verdict T c call k l ctx M' y y' : P _).via f := rfl
end Rime.BoundSessions.Agreement.Sess
