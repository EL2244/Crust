import Freshet.Proof.Core.Counts
/-! # Counting calls that a potential pays

`Paid o φ c n` says that from every state the code `c` makes at most `n` calls that `o` marks, beside those that the fall of
the potential `φ` pays. It counts steps that run once in a whole run. -/
noncomputable section
namespace Freshet.Dealing
open Common Classical
open Freshet.Core.Counts (Within Budget within_bind within_pure within_bind' within_map within_budget_mono within_weaken)

section General
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool}
/-- A program with at most `n` marked calls leaves at least `c` of a count `n + c`. -/
theorem within_of_calls {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (c : ℕ) : Within o (fun _ m => c ≤ m) p (n + c) := by
  induction p generalizing n with
  | ret a => exact Nat.le_add_left _ _
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show n + c - (o x).toNat = n - (o x).toNat + c by have := hp.1; omega]
/-- Counts add along a bind whose second part is counted on the results that the first can return. -/
theorem calls_bind_leaves {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a)
    (hl : Leaves P p) (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hl).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) (hl x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (hl r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
end General

variable {σ Q Q' α β γ δ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {φ : σ → ℕ}
/-- The count that is left pays the potential of the last state. -/
abbrev Left (φ : σ → ℕ) : α × σ → ℕ → Prop := Budget (fun r => φ r.2) fun _ => True
/-- From every state, `c` makes at most `n` marked calls beside those that `φ` pays. -/
structure Paid (o : Q → Bool) (φ : σ → ℕ) (c : StateT σ (Prog Q R) α) (n : ℕ) : Prop where
  out : ∀ s, Within o (Left φ) (c.run s) (n + φ s)

/-- A host that its potential pays, with `k` marked calls more for each call that `o'` marks. -/
theorem serve_paid {o' : Q' → Bool} {h : (x : Q') → σ → Prog Q R (R' x × σ)} {k : ℕ}
    (hh : ∀ x s, Within o (Left φ) (h x s) (k * (o' x).toNat + φ s)) {p : Prog Q' R' α} {m : ℕ} (hp : p.Calls o' m) (s : σ) :
    Within o (Left φ) (p.serve h s) (k * m + φ s) := by
  induction p generalizing m s with
  | ret a => exact ⟨Nat.le_add_left _ _, trivial⟩
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih =>
    have shift : ∀ {β : Type} {p : Prog Q R (β × σ)} {n : ℕ} (c : ℕ), Within o (Left φ) p n →
        Within o (fun r m => c + φ r.2 ≤ m) p (c + n) := fun {β p n} c h => by
      induction p generalizing n with
      | ret a => exact Nat.add_le_add_left h.1 c
      | draw l k ih => exact fun b => ih b (h b)
      | ask x k ih =>
        refine ⟨h.1.trans (Nat.le_add_left _ _), fun r => ?_⟩
        rw [Nat.add_sub_assoc h.1]; exact ih r (h.2 r)
    have e : k * m + φ s = k * (m - (o' x).toNat) + (k * (o' x).toNat + φ s) := by
      rw [← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hp.1]
    rw [e]
    exact within_bind' (shift _ (hh x s)) fun r c hc => within_budget_mono (ih r.1 (hp.2 r.1) r.2) hc
theorem calls_of_within {B : α → ℕ → Prop} {p : Prog Q R α} {n : ℕ} (h : Within o B p n) : p.Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A program that keeps the state, or gives a state of no larger potential. -/
theorem within_keep {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (s : σ) {f : α → β × σ} (hf : ∀ a, φ (f a).2 ≤ φ s) :
    Within o (Left φ) (p >>= fun a => pure (f a)) (n + φ s) :=
  within_bind' (within_of_calls hp _) fun a _ h => within_pure ⟨(hf a).trans h, trivial⟩

namespace Paid
variable {c : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {a b n : ℕ}
theorem mono (h : Paid o φ c a) (l : a ≤ b) : Paid o φ c b := ⟨fun s => within_budget_mono (h.out s) (by omega)⟩
theorem zero (h : Paid o φ c 0) (n : ℕ) : Paid o φ c n := h.mono (Nat.zero_le _)
theorem fn {g : σ → Prog Q R (α × σ)} (h : ∀ s, Within o (Left φ) (g s) (n + φ s)) :
    Paid o φ (g : StateT σ (Prog Q R) α) n := ⟨h⟩
theorem pure (x : α) (n : ℕ) : Paid o φ (Pure.pure x : StateT σ (Prog Q R) α) n :=
  ⟨fun _ => within_pure ⟨Nat.le_add_left _ _, trivial⟩⟩
theorem bind (h : Paid o φ c a) (hf : ∀ x, Paid o φ (f x) b) : Paid o φ (c >>= f) (a + b) := ⟨fun s => by
  have shift : ∀ {p : Prog Q R (α × σ)} {n : ℕ}, Within o (Left φ) p n → Within o (fun r m => b + φ r.2 ≤ m) p (b + n) :=
    fun {p n} h => by
      induction p generalizing n with
      | ret a => exact Nat.add_le_add_left h.1 b
      | draw l k ih => exact fun b => ih b (h b)
      | ask x k ih =>
        refine ⟨h.1.trans (Nat.le_add_left _ _), fun r => ?_⟩
        rw [Nat.add_sub_assoc h.1]; exact ih r (h.2 r)
  rw [show a + b + φ s = b + (a + φ s) by omega]
  exact within_bind' (shift (h.out s)) fun r m hm => within_budget_mono ((hf r.1).out r.2) hm⟩
theorem bind0 (h : Paid o φ c 0) (hf : ∀ x, Paid o φ (f x) n) : Paid o φ (c >>= f) n := (h.bind hf).mono (by omega)
theorem bindL (h : Paid o φ c n) (hf : ∀ x, Paid o φ (f x) 0) : Paid o φ (c >>= f) n := h.bind hf
theorem map {g : α → β} (h : Paid o φ c n) : Paid o φ (g <$> c) n := by
  rw [← bind_pure_comp]; exact h.bindL fun _ => pure ..
theorem ite {c : Prop} [Decidable c] {x y : StateT σ (Prog Q R) α} (h : Paid o φ x n) (h' : Paid o φ y n) :
    Paid o φ (if c then x else y) n := by split <;> assumption
theorem dite {c : Prop} [Decidable c] {x : c → StateT σ (Prog Q R) α} {y : ¬c → StateT σ (Prog Q R) α}
    (h : ∀ hc, Paid o φ (x hc) n) (h' : ∀ hc, Paid o φ (y hc) n) : Paid o φ (dite c x y) n := by
  split; exacts [h _, h' _]
theorem get (n : ℕ) : Paid o φ (MonadState.get : StateT σ (Prog Q R) σ) n :=
  ⟨fun _ => within_pure ⟨Nat.le_add_left _ _, trivial⟩⟩
/-- Code that reads the state first, counted from that state. -/
theorem get_bind {f : σ → StateT σ (Prog Q R) β} (h : ∀ s, Within o (Left φ) ((f s).run s) (n + φ s)) :
    Paid o φ (MonadState.get >>= f) n := ⟨h⟩
theorem modify {g : σ → σ} (hg : ∀ s, φ (g s) ≤ φ s) (n : ℕ) :
    Paid o φ (_root_.modify g : StateT σ (Prog Q R) PUnit) n :=
  ⟨fun s => within_pure ⟨(hg s).trans (Nat.le_add_left _ _), trivial⟩⟩
theorem lift {p : Prog Q R α} (h : p.Calls o n) : Paid o φ (StateT.lift p : StateT σ (Prog Q R) α) n :=
  ⟨fun s => within_keep h s fun _ => le_rfl⟩
theorem forN {l : List γ} {g : γ → StateT σ (Prog Q R) PUnit} (h : ∀ x, Paid o φ (g x) n) :
    Paid o φ (l.forM g) (l.length * n) := by
  induction l with
  | nil => exact pure ..
  | cons x l ih => exact (bind (h x) fun _ => ih).mono (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem forM {l : List γ} {g : γ → StateT σ (Prog Q R) PUnit} (h : ∀ x, Paid o φ (g x) 0) : Paid o φ (l.forM g) n :=
  (forN h).mono (by omega)
theorem foldlM {l : List γ} {g : δ → γ → StateT σ (Prog Q R) δ} (init : δ) (h : ∀ d x, Paid o φ (g d x) 0) :
    Paid o φ (l.foldlM g init) n := by
  induction l generalizing init with
  | nil => exact pure ..
  | cons x l ih => exact bind0 (h init x) fun d => ih d
theorem digest {hash : Bytes → StateT σ (Prog Q R) Out} (hh : ∀ x, Paid o φ (hash x) 0) (pk : PK) (m : Bytes) :
    Paid o φ (Common.digest hash pk m) 0 := (hh _).bind0 fun _ => (hh _).bindL fun _ => pure ..
theorem challengeOf {hash : Bytes → StateT σ (Prog Q R) Out} (hh : ∀ x, Paid o φ (hash x) 0) (mu : Bytes)
    (w1 : Vec 6 (ZMod 16)) : Paid o φ (Common.challengeOf hash mu w1) 0 := (hh _).bind0 fun _ => (hh _).bindL fun _ => pure ..
end Paid
end Freshet.Dealing
