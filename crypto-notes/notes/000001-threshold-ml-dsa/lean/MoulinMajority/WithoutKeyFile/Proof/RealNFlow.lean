import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.FlowBase
import MoulinMajority.WithoutKeyFile.Proof.Approvals.CoreFlow
noncomputable section
namespace MoulinMajority.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile MoulinMajority.WithoutKeyFile.Approvals.Core
variable {G : Setup} {β γ : Type} (t : Task G) (i : Party G)

def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lastAt : ℕ := match t with | .keygen _ => 27 | .reshare .. => 6 | .batch .. => 0
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Fits (l : Party G → Vals) : Prop :=
  (fit G.point t.parties t.f l).isSome ∧ ∀ S key ρ, t = .reshare S key ρ → (fit G.point t.receivers (G.f ρ) l).isSome
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Listing (m : Outgoing G OutputShares) : Prop :=
  m.echo = t.parties ∪ t.receivers ∧ m.lists = true ∧ m.spread = false ∧ ∀ o j j', (m.body o).entry j = (m.body o).entry j'
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Lists (fin : β → List (Broadcast G) → Prop) : PostCommit G β → List (Broadcast G) → Prop
  | .done a, past => fin a past
  | .fail, _ => True
  | .send m k, past => (past.length + 1 = ByteMove.Tie.lastAt t → ByteMove.Tie.Listing t m) ∧ ∀ r l, (m.spread = false → l = r.list) → Lists fin (k r l) (r :: past)
  | .ask x k, past => (isStore x = true → ∀ r ∈ past.head?, ByteMove.Tie.Fits t r.list) ∧ ∀ y, Lists fin (k y) past
variable {t i} {fin : β → List (Broadcast G) → Prop} {past : List (Broadcast G)}
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_bind {p : PostCommit G γ} {f : γ → PostCommit G β} (h : ByteMove.Tie.Lists t (fun a past => ByteMove.Tie.Lists t fin (f a) past) p past) :
    ByteMove.Tie.Lists t fin (p >>= f) past := by
  induction p generalizing past with
  | done a => exact h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l u => ih r l (h.2 r l u)⟩
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_require {p : Prop} {fin : Unit → List (Broadcast G) → Prop} (h : p → fin () past) : ByteMove.Tie.Lists t fin (require p) past := by
  unfold require; split_ifs with c
  exacts [h c, trivial]
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_fitted {s f l} {fin : (ℕ → Vals) → List (Broadcast G) → Prop} (h : ∀ c, fit G.point s f l = some c → fin c past) :
    ByteMove.Tie.Lists t fin (fitted s f l) past := by
  unfold fitted; rcases e : fit G.point s f l with _ | c
  exacts [trivial, h c e]
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_flight {m : Outgoing G OutputShares} {fin : Broadcast G × (Party G → Vals) → List (Broadcast G) → Prop}
    (n : past.length + 1 ≠ ByteMove.Tie.lastAt t) (h : ∀ r l, fin (r, l) (r :: past)) : ByteMove.Tie.Lists t fin (exchange m) past :=
  ⟨fun e => (n e).elim, fun r l _ => h r l⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_listing {s e x step} {fin : (Party G → Vals) → List (Broadcast G) → Prop}
    (n : past.length + 1 = ByteMove.Tie.lastAt t → e = t.parties ∪ t.receivers ∧ i ∈ s) (h : ∀ r, fin r.list (r :: past)) :
    ByteMove.Tie.Lists t fin (listing i s e x step) past :=
  ⟨fun u => ⟨(n u).1, decide_eq_true (n u).2, rfl, fun _ _ _ => rfl⟩, fun r l u => by rw [u rfl]; exact h r⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_ask {x : Ask} {fin : x.Ans → List (Broadcast G) → Prop} (s : isStore x = false) (h : ∀ y, fin y past) :
    ByteMove.Tie.Lists t fin (ask x) past := ⟨fun e => (by rw [s] at e; cases e), h⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_storing {s key share} {fin : Unit → List (Broadcast G) → Prop} (n : past.length + 1 ≠ ByteMove.Tie.lastAt t)
    (k : ∀ r ∈ past.head?, ByteMove.Tie.Fits t r.list) (h : ∀ r, fin () (r :: past)) : ByteMove.Tie.Lists t fin (storing s key share) past :=
  ⟨fun _ => k, fun _ => ⟨fun e => (n e).elim, fun r _ _ => ⟨nofun, fun _ => h r⟩⟩⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_keying {ρ rid no of} (m : i ∈ (Task.keygen ρ : Task G).parties) (h : past.length = 23) :
    ByteMove.Tie.Lists (.keygen ρ) (fun _ _ => True) ((fun _ => none) <$> keygenFinish (.keygen ρ) i rid no of : PostCommit G (Option ReadyBatch)) past := by
  refine ByteMove.Tie.lists_bind ?_
  unfold keygenFinish openChecked openBatched
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_flight (by simp [ByteMove.Tie.lastAt, h]) fun r₁ _ => ?_)
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_bind (ByteMove.Tie.lists_listing (by simp [ByteMove.Tie.lastAt, h]) fun r₂ => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_fitted fun c e => ?_)))
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_ask rfl fun A => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_ask rfl fun g => ?_))
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_bind (ByteMove.Tie.lists_flight (by simp [ByteMove.Tie.lastAt, h]) fun r₃ _ => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_fitted fun _ _ => ?_)))
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_listing (fun _ => ⟨(union_empty _).symm, m⟩) fun r₄ => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_fitted fun c' e' => ?_))
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_require fun _ => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_require fun _ => ?_))
  refine ByteMove.Tie.lists_storing (by simp [ByteMove.Tie.lastAt, h]) (fun r u => ?_) fun r => trivial
  cases u; exact ⟨by rw [e']; rfl, nofun⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_handing {S key ρ no} (m : i ∈ (Task.reshare S key ρ : Task G).parties ∪ (Task.reshare S key ρ : Task G).receivers) (h : past.length = 3) :
    ByteMove.Tie.Lists (.reshare S key ρ) (fun _ _ => True) ((fun _ => none) <$> resharing (.reshare S key ρ) i key ρ no : PostCommit G (Option ReadyBatch)) past := by
  refine ByteMove.Tie.lists_bind ?_
  unfold resharing
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_flight (by simp [ByteMove.Tie.lastAt, h]) fun r₁ _ => ?_)
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_listing (by simp [ByteMove.Tie.lastAt, h]) fun r₂ => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_fitted fun _ _ => ?_))
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_listing (fun _ => ⟨rfl, m⟩) fun r₃ => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_require fun u => ?_))
  refine ByteMove.Tie.lists_bind (ByteMove.Tie.lists_fitted fun _ e => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_fitted fun _ e' => ByteMove.Tie.lists_bind (ByteMove.Tie.lists_require fun _ => ?_)))
  refine ByteMove.Tie.lists_storing (by simp [ByteMove.Tie.lastAt, h]) (fun r u => ?_) fun r => trivial
  cases u; exact ⟨by rw [e]; rfl, fun _ _ _ u => by cases u; rw [e']; rfl⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.lists_batch {S key K} {p : PostCommit G β} {fin' b} (g : Good (.batch S key K) i fin' p past b) :
    ByteMove.Tie.Lists (.batch S key K) (fun _ _ => True) p past := by
  induction p generalizing past b with
  | done a => trivial
  | fail => trivial
  | send m k ih => exact ⟨nofun, fun r l u => ih r l (g.2 r l u)⟩
  | ask x k ih =>
    refine ⟨fun e => ?_, fun y => ih y (g.2 y)⟩
    cases x with
    | store => exact g.1.2.1.elim
    | _ => cases e
end MoulinMajority.ByteMove.Tie
