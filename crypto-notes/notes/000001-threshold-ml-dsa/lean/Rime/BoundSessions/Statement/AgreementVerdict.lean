import Rime.BoundSessions.Model.Protocol
import Rime.BoundSessions.Statement.AgreementEvent
/-! # Bound sessions: the event of agreement as a verdict -/
noncomputable section
namespace Rime.BoundSessions.Agreement
open Classical Shared.Games Common
/-- The one event of this game. -/
inductive Event | apart
/-- The verdict reads the records alone: it holds if they meet Apart. -/
def verdict {G : Setting} (_ : Signer G) {Q : Type} {R : Q → Type} (_ : Event) (_ : Bytes → Prog Q R Out) (_ : PK)
    (l : List (Party G × Note G)) (_ _ _ _ : Bytes) : Prog Q R Bool := pure (decide (Sessions.Apart G l))
end Rime.BoundSessions.Agreement
