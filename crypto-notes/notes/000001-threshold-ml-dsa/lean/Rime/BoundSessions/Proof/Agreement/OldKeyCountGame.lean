import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.KeyGeneration.CountGame
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Cost cost_bind cost_pointOf cost_pure)
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Agreement.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Q : Type} {R : Q → Type}
theorem cost_verdict {hash : Bytes → Prog Q R Out} (_ : ∀ y, Cost (hash y) 1) (c : Event) (k : PK) (l : List (Party G × Note G))
    (ctx M a b : Bytes) : Cost (verdict T c hash k l ctx M a b) 14 :=
  (cost_pure _).le (by omega)
end Rime.BoundSessions.Agreement.Keygen
