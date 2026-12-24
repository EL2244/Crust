import Meta.Num
import Sylvanite.Proof.Leak.Bound.Hasher
/-! Runs that refill a stream k times and take s further steps. -/
open Aeneas Aeneas.Std Result
namespace Sylvanite.Leak.Bound
variable [Wt] {α β : Type} {Z : ℕ}

def cst (Z k s : ℕ) : Cost := ⟨s + 1024 * k, Z, 4 * k, num(4 * digestBytes + 96) * k⟩

def A (Z : ℕ) (m : Result α) (t : Trace) (P : α → ℕ → ℕ → Prop) : Prop :=
  ∀ a, m = ok a → ∃ k s, P a k s ∧ W t (cst Z k s)

theorem W.cst_add {t u k s k' s'} (h : W t (cst Z k s)) (h' : W u (cst Z k' s')) :
    W (t ++ u) (cst Z (k + k') (s + s')) :=
  (h.append h').le (by simp only [Cost.Le, Cost.add, cst]; refine ⟨by omega, by simp, by omega, by omega⟩)
theorem W.cst1 {t} (h : W t one) : W t (cst Z 0 1) := h.le (by simp [Cost.Le, one, cst])
theorem W.cstA {n} (h : n ≤ Z) : W [.alloc n] (cst Z 0 1) := (W.alloc h).le (by simp [Cost.Le, cst])

variable {P : α → ℕ → ℕ → Prop} {Q : β → ℕ → ℕ → Prop}

theorem A.mono {P' : α → ℕ → ℕ → Prop} {m t} (h : A Z m t P) (l : ∀ a k s, P a k s → P' a k s) : A Z m t P' :=
  fun a e => let ⟨k, s, p, w⟩ := h a e; ⟨k, s, l a k s p, w⟩
theorem A.ok {a} (h : P a 0 1) : A Z (ok a) [.op] P := fun _ e => Result.ok_injective e ▸ ⟨0, 1, h, W.op.cst1⟩
theorem A.pre {p m t} (w : W p (cst Z 0 1)) (h : A Z m t fun a k s => P a k (s + 1)) : A Z m (p ++ t) P := fun a e => by
  obtain ⟨k, s, q, w'⟩ := h a e
  exact ⟨k, s + 1, q, by simpa [Nat.add_comm] using w.cst_add w'⟩
theorem A.arm {i m t} (h : A Z m t fun a k s => P a k (s + 1)) : A Z m (Tr.arm i t) P :=
  A.pre (p := [.arm i]) (W.cst1 (W.single (.arm i) (by simp))) h
theorem A.call {m t} (h : A Z m t fun a k s => P a k (s + 2)) : A Z m (Tr.call t) P :=
  A.pre (p := [.call]) (W.cst1 (W.single .call (by simp))) fun a e => by
    obtain ⟨k, s, q, w'⟩ := h a e
    exact ⟨k, s + 1, q, by simpa using w'.cst_add (W.cst1 (W.single .ret (by simp)))⟩
theorem A.bind {m t} {f : α → Result β} {u : α → Trace} (h : A Z m t P)
    (hk : ∀ a k s, P a k s → A Z (f a) (u a) fun b k' s' => Q b (k + k') (s + s')) :
    A Z (m >>= f) (Tr.seq t m u) Q := fun b e => by
  obtain ⟨a, ha, e⟩ := bind_eq_ok e
  obtain ⟨k, s, p, w⟩ := h a ha
  obtain ⟨k', s', q, w'⟩ := hk a k s p b e
  exact ⟨_, _, q, by simpa [Tr.seq, ha] using w.cst_add w'⟩
theorem A.step {R : α → Prop} {m t} {f : α → Result β} {u : α → Trace} (v : V m R) (w : W t (cst Z 0 1))
    (hk : ∀ a, R a → A Z (f a) (u a) fun b k s => Q b k (s + 1)) : A Z (m >>= f) (Tr.seq t m u) Q :=
  A.bind (P := fun a k s => R a ∧ k = 0 ∧ s = 1) (fun a e => ⟨0, 1, ⟨v a e, rfl, rfl⟩, w⟩)
    (by rintro a _ _ ⟨r, rfl, rfl⟩; exact (hk a r).mono fun _ _ _ h => by simpa [Nat.add_comm] using h)
theorem A.bindCall {m t} {f : α → Result β} {u : α → Trace} (h : A Z m t P)
    (hk : ∀ a k s, P a k s → A Z (f a) (u a) fun b k' s' => Q b (k + k') (s + 2 + s')) :
    A Z (m >>= f) (Tr.seq (Tr.call t) m u) Q :=
  A.bind (P := fun a k s => ∃ s0, P a k s0 ∧ s = s0 + 2) (A.call (h.mono fun _ _ s p => ⟨s, p, rfl⟩))
    (by rintro a k _ ⟨s, p, rfl⟩; exact hk a k s p)
theorem V.any (m : Result α) : V m fun _ => True := fun _ _ => trivial
theorem A.ite {p : Prop} [Decidable p] {a b : Result α} {ta tb} (ha : p → A Z a ta P) (hb : ¬ p → A Z b tb P) :
    A Z (ite p a b) (ite p ta tb) P := by
  by_cases h : p <;> simp only [h, if_true, if_false]; exacts [ha h, hb h]
def Nx (I : α → ℕ → ℕ → Prop) (Q : β → ℕ → ℕ → Prop) (k s : ℕ) : ControlFlow α β → ℕ → ℕ → Prop
  | .cont y, k', s' => I y (k + k') (s + s')
  | .done z, k', s' => Q z (k + k') (s + s')
theorem A.loop {body : α → Result (ControlFlow α β)} {bt x} (I : α → ℕ → ℕ → Prop)
    (h : ∀ x k s, I x k s → A Z (body x) (bt x) (Nx I Q k s)) (h0 : I x 0 0) :
    A Z (loop body x) (Tr.loop body bt x) Q := fun y e => by
  obtain ⟨xs, it⟩ := Iter.of_ok e
  rw [it.tr]
  suffices ∀ k s, I x k s → ∃ k' s', Q y (k + k') (s + s') ∧ W (xs.flatMap bt) (cst Z k' s') by
    simpa using this 0 0 h0
  clear e h0
  induction it with
  | done e => intro k s i; simpa [Nx] using h _ k s i _ e
  | cont e _ ih =>
    intro k s i
    obtain ⟨k1, s1, p, w⟩ := h _ k s i _ e
    obtain ⟨k2, s2, q, w'⟩ := ih _ _ p
    exact ⟨k1 + k2, s1 + s2, by simpa [Nat.add_assoc] using q, by simpa using w.cst_add w'⟩
theorem A.toB {R : α → Prop} {m t c} (h : A Z m t fun a k s => R a ∧ (cst Z k s).Le c) : B m t R c :=
  fun a e => let ⟨_, _, p, w⟩ := h a e; ⟨p.1, w.le p.2⟩
end Sylvanite.Leak.Bound
