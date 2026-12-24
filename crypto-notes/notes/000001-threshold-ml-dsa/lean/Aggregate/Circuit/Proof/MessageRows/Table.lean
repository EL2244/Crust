import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Statement.MessageRows

open Aggregate.Circuit Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Rounds.Circ.Slot.Each

open Aggregate.Circuit.Rounds.Circ

variable {F : Type} [CommRing F]

theorem eqN_congr {n : ℕ} {x y : ℕ → F} (h : ∀ i < n, x i = y i) (j : ℕ) : eqN n x j = eqN n y j :=
  prod_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem eqN_add (a b : ℕ) (x : ℕ → F) (u v : ℕ) (hu : u < 2 ^ a) :
    eqN (a + b) x (u + 2 ^ a * v) = eqN a x u * eqN b (fun i => x (a + i)) v := by
  unfold eqN
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [add_comm u, Nat.testBit_two_pow_mul_add _ hu, if_pos (mem_range.1 hi)]
  · refine prod_congr rfl fun i _ => ?_
    rw [add_comm u, Nat.testBit_two_pow_mul_add _ hu, if_neg (show ¬ a + i < a by omega),
      Nat.add_sub_cancel_left]

theorem eqN_pad (a n : ℕ) (x : ℕ → F) (j : ℕ) (hj : j < 2 ^ a) (h : a ≤ n) :
    eqN n x j = eqN a x j * ∏ i ∈ Ico a n, (1 - x i) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := eqN_add a b x j 0 hj
  rw [Nat.mul_zero, Nat.add_zero] at e
  rw [e, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  simp [eqN]

theorem eqN_zero (n : ℕ) (x : ℕ → F) (j i : ℕ) (hi : i < n) (hb : j.testBit i = true) (hx : x i = 0) :
    eqN n x j = 0 :=
  prod_eq_zero (mem_range.2 hi) (by simp [hb, hx])

theorem lt_of_bit {n j i : ℕ} (hj : j < 2 ^ n) (hb : j.testBit i = true) : i < n := by
  by_contra hl
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hl)))] at hb
  exact absurd hb (by simp)

theorem eqN_bits (n c j : ℕ) (hc : c < 2 ^ n) (hj : j < 2 ^ n) :
    eqN n (fun i => (el (c.testBit i) : F)) j = if j = c then 1 else 0 := by
  split_ifs with h
  · subst h
    exact prod_eq_one fun i _ => by cases h : j.testBit i <;> simp [el, h]
  · obtain ⟨i, hi⟩ : ∃ i, j.testBit i ≠ c.testBit i := by
      by_contra hn
      exact h (Nat.eq_of_testBit_eq fun i => by by_contra h'; exact hn ⟨i, h'⟩)
    have hn : i < n := by
      cases h1 : j.testBit i
      · cases h2 : c.testBit i
        · exact absurd (h1.trans h2.symm) hi
        · exact lt_of_bit hc h2
      · exact lt_of_bit hj h1
    refine prod_eq_zero (mem_range.2 hn) ?_
    cases h1 : j.testBit i <;> cases h2 : c.testBit i <;> simp [el, h1, h2] at hi ⊢

theorem ext_bits (n : ℕ) (f : ℕ → F) (c : ℕ) (hc : c < 2 ^ n) : ext n f (fun i => el (c.testBit i)) = f c := by
  unfold ext
  rw [sum_eq_single c (fun j hj hne => by rw [eqN_bits n c j hc (mem_range.1 hj), if_neg hne, zero_mul])
    (fun h => absurd (mem_range.2 hc) h), eqN_bits n c c hc hc, if_pos rfl, one_mul]

end Aggregate.Circuit.Rounds.Circ.Slot.Each
