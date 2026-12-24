import Moulin.Proof.Renyi.NumTabKron

open Finset Polynomial
namespace Moulin.Proof.Renyi.Tab

def mom {α : Type} [Fintype α] (X : α → ℤ) (k : ℕ) : ℤ := ∑ a, X a ^ k

def Ev {α : Type} [Fintype α] (X : α → ℤ) (u : ℕ → ℕ) : Prop :=
  (∀ i, mom X (2 * i) = u i) ∧ ∀ k, Odd k → mom X k = 0

lemma sum_even {R : Type} [AddCommMonoid R] (f : ℕ → R) (hf : ∀ k, Odd k → f k = 0) (j : ℕ) :
    ∑ k ∈ range (2 * j + 1), f k = ∑ i ∈ range (j + 1), f (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hf (2 * j + 1) (odd_two_mul_add_one j), add_zero, sum_range_succ _ (j + 1)]
    rfl

def plus {α β : Type} (X : α → ℤ) (Y : β → ℤ) (p : α × β) : ℤ := X p.1 + Y p.2

lemma mom_plus {α β : Type} [Fintype α] [Fintype β] (X : α → ℤ) (Y : β → ℤ) (n : ℕ) :
    mom (plus X Y) n = ∑ k ∈ range (n + 1), mom X k * mom Y (n - k) * n.choose k := by
  unfold mom plus
  simp only [add_pow]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]

lemma Ev.plus {α β : Type} [Fintype α] [Fintype β] {X : α → ℤ} {Y : β → ℤ} {u v : ℕ → ℕ}
    (hX : Ev X u) (hY : Ev Y v) : Ev (Tab.plus X Y) (bconv u v) := by
  constructor
  · intro j
    rw [mom_plus, sum_even _ (fun k hk => by rw [hX.2 k hk]; simp), bconv]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [hX.1, show 2 * j - 2 * i = 2 * (j - i) by omega, hY.1]
  · intro n hn
    rw [mom_plus]
    refine sum_eq_zero fun k hk => ?_
    have := mem_range.1 hk
    rcases Nat.even_or_odd k with h | h
    · rw [hY.2 (n - k) (Nat.Odd.sub_even (by omega) hn h)]; simp
    · rw [hX.2 k h]; simp

end Moulin.Proof.Renyi.Tab
