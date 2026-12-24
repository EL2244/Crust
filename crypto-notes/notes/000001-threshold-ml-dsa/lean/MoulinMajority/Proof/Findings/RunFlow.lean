import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Model.Coordinator
import MoulinMajority.Proof.FlowBase
noncomputable section
namespace MoulinMajority.Find
open Classical
variable {G : Setup} {β γ δ : Type}

def Walks (Q : β → List (Broadcast G) → Prop) : PreCommit G β → List (Broadcast G) → Prop
  | .done b, l => Q b l
  | .fail, _ => False
  | .send _ _, [] => True
  | .send _ k, r :: l => Walks Q (k r r.list) l
  | .ask x _, _ => x.elim

theorem walks_bind (Q : γ → List (Broadcast G) → Prop) (p : PreCommit G β) (f : β → PreCommit G γ) (l : List (Broadcast G)) :
    Walks Q (p >>= f) l ↔ Walks (fun b l' => Walks Q (f b) l') p l := by
  induction p generalizing l with
  | done b => rfl
  | fail => exact Iff.rfl
  | send s k ih =>
    cases l with
    | nil => exact Iff.rfl
    | cons r l => exact ih r r.list l
  | ask x k ih => exact x.elim

theorem after_ne_fail {Q : β → List (Broadcast G) → Prop} (p : PreCommit G β) (l : List (Broadcast G)) (h : Walks Q p l) :
    p.after (l.map fun r => (r, r.list)) ≠ .fail := by
  induction p generalizing l with
  | done b => cases l <;> simp [PartySteps.after]
  | fail => exact h.elim
  | send s k ih =>
    cases l with
    | nil => simp [PartySteps.after]
    | cons r l => exact ih r r.list l h
  | ask x k ih => exact x.elim

theorem walks_require {Q : Unit → List (Broadcast G) → Prop} {P : Prop} {l : List (Broadcast G)} (hp : P) (hq : Q () l) :
    Walks Q (require P) l := by
  unfold require; rw [if_pos hp]; exact hq

def Ends : PreCommit G β → List (Broadcast G) → ℕ → β → Prop
  | .done b, _, 0, b' => b = b'
  | .send _ k, r :: l, n + 1, b => Ends (k r r.list) l n b
  | _, _, _, _ => False

theorem walks_of_ends {Q : γ → List (Broadcast G) → Prop} {p : PreCommit G β} {f : β → PreCommit G γ} {l : List (Broadcast G)} {k : ℕ}
    {b : β} (h : Ends p l k b) : Walks Q (p >>= f) l ↔ Walks Q (f b) (l.drop k) := by
  rw [walks_bind]
  induction p generalizing l k with
  | done b' =>
    cases k with
    | zero => cases h; rfl
    | succ k => exact h.elim
  | fail => cases k <;> exact h.elim
  | send s c ih =>
    cases l with
    | nil => cases k <;> exact h.elim
    | cons r l =>
      cases k with
      | zero => exact h.elim
      | succ k => exact ih r r.list h
  | ask x c ih => exact x.elim

theorem replayed_of_ends {p : PreCommit G β} {f : β → PreCommit G γ} {l : List (Broadcast G)} {k : ℕ} {b : β} (h : Ends p l k b) :
    replayed (p >>= f) l = replayed p l ++ replayed (f b) (l.drop k) ∧ (replayed p l).length = k := by
  induction p generalizing l k with
  | done b' =>
    cases k with
    | zero => cases h; cases l <;> exact ⟨rfl, rfl⟩
    | succ k => exact h.elim
  | fail => cases k <;> exact h.elim
  | send s c ih =>
    cases l with
    | nil => cases k <;> exact h.elim
    | cons r l =>
      cases k with
      | zero => exact h.elim
      | succ k =>
        obtain ⟨e, n⟩ := ih r r.list h
        refine ⟨?_, by simp [replayed, n]⟩
        show s :: replayed (c r r.list >>= f) l = _
        rw [e]; rfl
  | ask x c ih => exact x.elim

theorem ends_flight (m : Outgoing G (PartyState G)) (r : Broadcast G) (l : List (Broadcast G)) : Ends (exchange m) (r :: l) 1 (r, r.list) := rfl

theorem flow_bind_assoc {δ : Type} (p : PreCommit G β) (f : β → PreCommit G γ) (g : γ → PreCommit G δ) :
    (p >>= f) >>= g = p >>= fun b => f b >>= g := by
  induction p with
  | done b => rfl
  | fail => rfl
  | send s k ih =>
    show PartySteps.send s (fun r l => (k r l >>= f) >>= g) = PartySteps.send s (fun r l => k r l >>= fun b => f b >>= g)
    congr 1; funext r l; exact ih r l
  | ask x k ih => exact x.elim

theorem flow_map_bind (p : PreCommit G β) (h : β → γ) (f : γ → PreCommit G δ) : (h <$> p) >>= f = p >>= fun b => f (h b) := by
  induction p with
  | done b => rfl
  | fail => rfl
  | send s k ih =>
    show PartySteps.send s (fun r l => (h <$> k r l) >>= f) = PartySteps.send s (fun r l => k r l >>= fun b => f (h b))
    congr 1; funext r l; exact ih r l
  | ask x k ih => exact x.elim

end MoulinMajority.Find
