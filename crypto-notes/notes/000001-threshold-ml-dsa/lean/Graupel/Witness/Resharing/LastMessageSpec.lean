import Graupel.Witness.LastMessage.Spec
import Graupel.Witness.Resharing.Spec
/-! # Graupel across resharing: controls for the count at the last message

The statements show that the later moment asks more than the first, and that its rule decides in both directions. The
control on the rule asks for an evaluator that passes every block, and it does not show that an attempt has a good
challenge. It signs in the first committee, and no control runs the last round in a later one. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)

/-- A command of the game of signing, for committee 0. Commands that a party of that game refuses are refused here too. -/
def command : Command Graupel.types → Command (types L kem.EK)
  | .other (.inl t) => .other (.inl (.inl t))
  | .sign ⟨h, S, msg, .inr b⟩ => .sign ⟨⟨h.key, if h.com = Graupel.committee (L.t 0) (L.n 0) then committee 0 else ⟨0, ∅, 0⟩⟩,
      S.image (0, ·), msg, .inl (.inr b)⟩
  | _ => .other (.inr (∅, 0))
/-- A move of the game of signing, made toward committee 0. -/
def lifted : (x : Move (Graupel.scheme F.base (L.t 0) (L.n 0))) → Player F x.Reply
  | .oracle z => call (Move.oracle (S := scheme F) (Sum.inl z))
  | .step i run x => Option.map (fun y => let o := y.1.elim id fun _ => .refused; (o, Graupel.notes o)) <$>
      call (Move.step (S := scheme F) (0, i) run (x.map command .inl))
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
/-- Each forgery at the first moment is one at the later moment. -/
def Later : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  forge F .opened C A ≤ forge F .answered C A
/-- Honest parties of committee 0 sign, and all blocks pass. The forger's signature counts if one signer was not sent the
last round. If all were, it counts only when no attempt had a good challenge. Both hold whatever values the coordinator
reports. -/
def CountsLate : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (t : Task) (I : Finset Attempt) msg,
  Fits C → Opened kem → L.t 0 ≤ #t.signers → (∀ j ∈ t.signers, j.val < L.n 0 ∧ (0, j) ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
  (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  let run (pk : PK) (l : Finset Party) := (Graupel.Control.stopped F.base (L.t 0) (L.n 0) lie pk t I msg l).via (lifted F)
  (∀ j ∈ t.signers, forge F .answered C (fun y => do
    let _ ← run y.1.1.pk (t.signers.erase j); breaker F y.1.1.pk msg) = 1) ∧
  (model F).adv (.random Oracles.dist) C (fun r g => (· ∧ ∃ a, (r.1 a).isSome) <$> goal F .answered r.2 g)
    (fun y => do let c ← run y.1.1.pk t.signers; (c, ·) <$> breaker F y.1.1.pk msg) = 0
end Graupel.Reshare.Control
