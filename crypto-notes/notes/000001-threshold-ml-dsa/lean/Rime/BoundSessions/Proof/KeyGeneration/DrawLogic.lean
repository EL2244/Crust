import Rime.BoundSessions.Proof.KeyGeneration.Up
import Rime.Proof.KeyGeneration.DrawLogic
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (Cp Cq cp_fail cp_lift cp_map cp_pure)
end Rime.BoundSessions.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {Z S S' α β : Type} {V : Z → Type}

variable (h : (z : Z) → S → PMF (V z × S)) (h' : (z : Z) → S' → PMF (V z × S'))
variable {h h'} {D : Prop} {N A A' : S → S' → Prop} {B B' : α → S → S' → Prop} {C : β → S → S' → Prop}
variable {G : Setting} {T : Signer G} {h : (z : Ora T ⊕ Cell G) → S → PMF (Below T z × S)}
  {h' : (z : Ora T ⊕ Cell G) → S' → PMF (Below T z × S')}
theorem cp_up {p p' : Low T α} (e : Cq h h' A B p p') : Cp h h' D N A B (up p) (up p') := cp_lift e
theorem cp_must {c : Prop} {f f' : Unit → Act T β} (n : ∀ t t', A t t' → N t t') (e : c → Cp h h' D N A C (f ()) (f' ())) :
    Cp h h' D N A C (must c >>= f) (must c >>= f') := by
  by_cases i : c
  · simpa only [must, if_pos i, pure_bind] using e i
  · simp only [must, if_neg i]; exact cp_fail n
theorem cp_got {o : Option α} {f f' : α → Act T β} (n : ∀ t t', A t t' → N t t') (e : ∀ a, o = some a → Cp h h' D N A C (f a) (f' a)) :
    Cp h h' D N A C (got o >>= f) (got o >>= f') := by
  cases o with
  | none => exact cp_fail n
  | some a => exact e a rfl
theorem cp_got' {o : Option α} (n : ∀ t t', A t t' → N t t') : Cp h h' D N A (fun _ => A) (got o) (got o) := by
  cases o with
  | none => exact cp_fail n
  | some a => exact cp_pure fun _ _ r => r
theorem cp_discard {p p' : Act T α} (e : Cp h h' D N A (fun _ => A) p p') : Cp h h' D N A (fun _ => A) (discard p) (discard p') :=
  cp_map (f := fun _ => ()) e
end Rime.BoundSessions.Keygen.Couple
