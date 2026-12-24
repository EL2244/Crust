import ExactSeeds.SlotBatch.Proof.Joined.CountsClerk
/-! # Budgets of calls with a test on the result and on what is left of the budget -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Counting
open Classical Finset Function Common
open SlotBatch.Joined.Proof

variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path the calls spend at most the budget, and the result meets `P` with a part of what is left. -/
def Pays (c : Q → ℕ) (P : α → ℕ → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, n => ∃ m ≤ n, P a m
  | .draw _ k, n => ∀ b, Pays c P (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Pays c P (k r) (n - c x)

namespace Pays
variable {c : Q → ℕ} {c' : Q' → ℕ} {P : α → ℕ → Prop} {P' : β → ℕ → Prop} {p : Prog Q R α} {a b n : ℕ}
theorem more (h : Pays c P p a) (l : a ≤ b) : Pays c P p b := by
  induction p generalizing a b with
  | ret x => exact h.imp fun _ e => ⟨e.1.trans l, e.2⟩
  | draw q k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem pure' {x : α} (h : P x a) (l : a ≤ n := by omega) : Pays c P (pure x : Prog Q R α) n := ⟨a, l, h⟩
theorem bind {f : α → Prog Q R β} (hp : Pays c P p n) (hf : ∀ x m, P x m → Pays c P' (f x) m) : Pays c P' (p >>= f) n := by
  induction p generalizing n with
  | ret x => obtain ⟨m, l, e⟩ := hp; exact (hf x m e).more l
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem map {f : α → β} (hp : Pays c P p n) (hf : ∀ x m, P x m → P' (f x) m) : Pays c P' (f <$> p) n :=
  bind (f := fun x => pure (f x)) hp fun x m e => pure' (hf x m e)
theorem weaken {P₂ : α → ℕ → Prop} (hp : Pays c P p n) (e : ∀ x m, P x m → P₂ x m) : Pays c P₂ p n := by
  induction p generalizing n with
  | ret x => exact hp.imp fun m h => ⟨h.1, e x m h.2⟩
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem of_spent (hp : p.Spent c a) (l : a + b ≤ n) : Pays c (fun _ m => m = b) p n := by
  induction p generalizing a n with
  | ret x => exact ⟨b, by omega, rfl⟩
  | draw q k ih => exact fun x => ih x (hp x) l
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => ih r (hp.2 r) (by have := hp.1; omega)⟩
/-- A first part spends `a`, and the rest has `b`. -/
theorem spend {f : α → Prog Q R β} (hp : p.Spent c a) (hf : ∀ x, Pays c P' (f x) b) (l : a + b ≤ n := by omega) :
    Pays c P' (p >>= f) n := (of_spent hp l).bind fun x _ e => e ▸ hf x
theorem first {f : α → Prog Q R β} (hp : p.Spent c 0) (hf : ∀ x, Pays c P' (f x) n) : Pays c P' (p >>= f) n := spend hp hf
theorem spend_map {f : α → β} (hp : p.Spent c a) (hf : ∀ x, P' (f x) b) (l : a + b ≤ n := by omega) : Pays c P' (f <$> p) n :=
  (of_spent hp l).map fun x _ e => e ▸ hf x
theorem ite {t : Prop} [Decidable t] {p' : Prog Q R α} (h : t → Pays c P p n) (h' : ¬ t → Pays c P p' n) :
    Pays c P (if t then p else p') n := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem frame (k : ℕ) (h : Pays c P p n) : Pays c (fun x m => ∃ m', P x m' ∧ m = m' + k) p (n + k) := by
  induction p generalizing n with
  | ret x => obtain ⟨m, l, e⟩ := h; exact ⟨m + k, by omega, m, e, rfl⟩
  | draw q f ih => exact fun x => ih x (h x)
  | ask x f ih => exact ⟨h.1.trans (by omega), fun r => (ih r (h.2 r)).more (by have := h.1; omega)⟩
theorem spent (h : Pays c P p n) : p.Spent c n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q f ih => exact fun x => ih x (h x)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A host that spends no more than the cost of each call keeps the budget. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Spent c' (c x)) (hp : Pays c P p n) (s : σ) :
    Pays c' (fun r m => P r.1 m) (p.serve h s) n := by
  induction p generalizing n s with
  | ret x => exact hp
  | draw q k ih => exact fun x => ih x (hp x) s
  | ask x k ih => exact spend (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Spent c' (c x)) (hp : Pays c P p n) : Pays c' P (p.via g) n := by
  induction p generalizing n with
  | ret x => exact hp
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact spend (hg x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)
/-- A host may keep a part of the budget for later calls, as its state says. -/
theorem run {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → ℕ → Prop}
    (hh : ∀ x s m, I s m → Pays c' (fun r m' => I r.2 m') (h x s) (c x + m)) (hp : p.Spent c n) {s : σ} {m : ℕ} (hs : I s m) :
    Pays c' (fun _ _ => True) (p.serve h s) (n + m) := by
  induction p generalizing n s m with
  | ret x => exact ⟨0, Nat.zero_le _, trivial⟩
  | draw q k ih => exact fun x => ih x (hp x) hs
  | ask x k ih =>
    refine (((hh x s m hs).frame (n - c x)).more (by have := hp.1; omega)).bind ?_
    rintro r _ ⟨m', e, rfl⟩
    exact (ih r.1 (hp.2 r.1) e).more (by omega)
end Pays
end ExactSeeds.Robust.Join.Proof.Counting
