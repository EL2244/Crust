import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.KeyGeneration.DrawLogic
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (Cq cq_next cq_pure)
end Rime.BoundSessions.Agreement.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {Z S S' α β : Type} {V : Z → Type}

variable (h : (z : Z) → S → PMF (V z × S)) (h' : (z : Z) → S' → PMF (V z × S'))
variable {h h'} {N A A' : S → S' → Prop}
theorem cq_verdict {G : Setting} {T : Signer G} {c k l ctx M a b} {f f' : Bytes → Prog Z V Out}
    (_ : ∀ y, Cq h h' A (fun _ => A) (f y) (f' y)) :
    Cq h h' A (fun _ => A) (verdict T c f k l ctx M a b) (verdict T c f' k l ctx M a b) :=
  cq_pure fun _ _ r => r
end Rime.BoundSessions.Agreement.Keygen.Couple
