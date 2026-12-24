import ExactSeeds.SlotBatch.Proof.Joined.TidySafe
import Common.Tools.Same
/-! # Programs whose calls meet a test that reads earlier calls -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Lined
open Common

variable {Q Q' α β σ μ μ' : Type} {R : Q → Type} {R' : Q' → Type}

/-- A watch on calls: a test of a call in a state, and the state after it. -/
structure Watch (Q μ : Type) where (ok : Q → μ → Prop) (next : Q → μ → μ)
/-- On each path, with draws in their supports and any answers, each call passes the test and the result meets `post`. -/
def Watch.Holds (w : Watch Q μ) (post : α → μ → Prop) : Prog Q R α → μ → Prop
  | .ret a, l => post a l
  | .draw p k, l => ∀ b ∈ p.support, Holds w post (k b) l
  | .ask x k, l => w.ok x l ∧ ∀ r, Holds w post (k r) (w.next x l)

namespace Watch.Holds
variable {w : Watch Q μ} {w' : Watch Q' μ'} {post post₁ : α → μ → Prop} {l : μ}
theorem mono {p : Prog Q R α} (h : w.Holds post p l) (hp : ∀ a l, post a l → post₁ a l) : w.Holds post₁ p l := by
  induction p generalizing l with
  | ret a => exact hp a l h
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem bind {mid : β → μ → Prop} {p : Prog Q R β} {f : β → Prog Q R α} (h : w.Holds mid p l)
    (hf : ∀ b l, mid b l → w.Holds post (f b) l) : w.Holds post (p >>= f) l := by
  induction p generalizing l with
  | ret a => exact hf a l h
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {p : Prog Q R β} {f : β → α} (h : w.Holds (fun b => post (f b)) p l) : w.Holds post (f <$> p) l :=
  bind h fun _ _ hb => hb
/-- Calls that pass the test and leave the state. -/
theorem of_safe {p : Prog Q R α} {P : α → Prop} (h : Safe (fun x => w.ok x l ∧ w.next x l = l) P p) :
    w.Holds (fun a l' => P a ∧ l' = l) p l := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.1, fun r => h.1.2.symm ▸ ih r (h.2 r)⟩
theorem serve {I : σ → μ → μ' → Prop} {p : Prog Q R α} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : w.Holds post p l)
    (hk : ∀ x s l l', w.ok x l → I s l l' → w'.Holds (fun r l'' => I r.2 (w.next x l) l'') (k x s) l') {s : σ} {l' : μ'}
    (hs : I s l l') : w'.Holds (fun r l'' => ∃ m, post r.1 m ∧ I r.2 m l'') (p.serve k s) l' := by
  induction p generalizing s l l' with
  | ret a => exact ⟨l, h, hs⟩
  | draw d f ih => exact fun b hb => ih b (h b hb) hs
  | ask x f ih => exact bind (hk x s l l' h.1 hs) fun r _ hr => ih r.1 (h.2 r.1) hr
theorem any (p : Prog Q R α) : (⟨fun _ _ => True, fun _ _ => ()⟩ : Watch Q Unit).Holds (fun _ _ => True) p () := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
end Watch.Holds

theorem same_safe {P : α → Prop} {p : Prog Q R α} (c : Safe (fun _ => True) P p) {f g : α → Prog Q R β}
    (e : ∀ a, P a → (f a).Same (g a)) : (p >>= f).Same (p >>= g) := by
  induction p with
  | ret a => exact e a c
  | draw d k ih => exact Prog.Same.sample_right d (f := fun b => k b >>= f) (f' := fun b => k b >>= g) fun b hb => ih b (c b hb)
  | ask x k ih => exact Prog.Same.call_right x (f := fun b => k b >>= f) (f' := fun b => k b >>= g) fun b => ih b (c.2 b)
end ExactSeeds.SlotBatch.Joined.Proof.Lined
