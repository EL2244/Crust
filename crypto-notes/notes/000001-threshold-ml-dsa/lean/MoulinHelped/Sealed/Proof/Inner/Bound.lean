import MoulinHelped.Sealed.Proof.Inner.Eval
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Sessions
open Classical Finset Function Moulin.Proof
variable {α β Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

structure Upto (c : Q → Bool) (p : Prog Q R α) (n : ℕ) : Prop where out : Law.Calls c p n
variable {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}
theorem Upto.ret (a : α) : Upto c (pure a : Prog Q R α) n := ⟨trivial⟩
theorem Upto.mono {p : Prog Q R α} (h : Upto c p n) (l : n ≤ m) : Upto c p m := ⟨Law.calls_mono h.1 l⟩
theorem Upto.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Upto c p n) (h' : ∀ a, Upto c (f a) m) : Upto c (p >>= f) (n + m) :=
  ⟨calls_le h.1 (fun a => (h' a).1) le_rfl⟩
theorem Upto.then {p : Prog Q R α} {f : α → Prog Q R β} (h : Upto c p 0) (h' : ∀ a, Upto c (f a) m) : Upto c (p >>= f) m :=
  (h.bind h').mono (Nat.zero_add m).le
theorem Upto.map {p : Prog Q R α} (f : α → β) (h : Upto c p n) : Upto c (f <$> p) n := ⟨Law.calls_map.2 h.1⟩
theorem Upto.each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ j, Upto c (f j) n) : Upto c (Common.each k f) (k * n) := ⟨calls_each fun j => (h j).1⟩
theorem Upto.each₀ {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ j, Upto c (f j) 0) : Upto c (Common.each k f) 0 := Upto.each h
theorem Upto.mapM {A : Type} {f : A → Prog Q R α} (h : ∀ j, Upto c (f j) n) (l : List A) : Upto c (l.mapM f) (l.length * n) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact ((h a).bind fun _ => ih.bind (m := 0) fun _ => .ret _).mono (by simp [Nat.add_mul, Nat.add_comm])
theorem Upto.ask (x : Q) (f : R x → α) (h : (c x).toNat ≤ n) : Upto c (.ask x fun y => .ret (f y)) n := ⟨h, fun _ => trivial⟩
theorem Upto.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Upto c p n) (u : ∀ x, Upto c' (r x) (c x).toNat) : Upto c' (p.via r) n := by
  induction p generalizing n with
  | ret a => exact .ret _
  | draw q k ih => exact ⟨fun b m => (ih b ⟨h.1 b m⟩).1⟩
  | ask x k ih => exact (Upto.bind (p := r x) (u x) fun y => ih y ⟨h.1.2 y⟩).mono (Nat.add_sub_of_le h.1.1).le
theorem Upto.any (p : Prog Q R α) : Upto (fun _ => false) p 0 := ⟨calls_none p⟩
theorem Upto.spends {p : Prog Q R α} (h : Upto c p n) {P : α → ℕ → Prop} (l : n ≤ m) (u : ∀ a k, m - n ≤ k → P a k) : Law.Spends c p m P :=
  Law.spends_of_calls h.1 l u

end MoulinHelped.Sessions
