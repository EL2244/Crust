import Aggregate.Unregistered.Proof.Key.Lg

open Finset

namespace Aggregate.Circuit.Unregistered.Lg

open Aggregate.Circuit.Unregistered
open Aggregate.Circuit.Rounds.Circ.Slot.Each (eqN)

variable {R : Type} [CommRing R]

theorem eqN_low (i : ℕ) (x : ℕ → R) (j : ℕ) (hj : j < 2 ^ i) : eqN (i + 1) x j = (1 - x i) * eqN i x j := by
  rw [eqN, Finset.prod_range_succ, Nat.testBit_eq_false_of_lt hj, eqN]
  simp [mul_comm]

theorem eqN_high (i : ℕ) (x : ℕ → R) (j : ℕ) (hj : j < 2 ^ i) : eqN (i + 1) x (2 ^ i + j) = x i * eqN i x j := by
  rw [eqN, Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hj, eqN, mul_comm]
  simp only [Bool.not_false, if_true]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.1 ht)]

theorem sum_low (i m : ℕ) (hm : m ≤ 2 ^ i) (xk xs : ℕ → R) :
    ∑ x ∈ range m, eqN (i + 1) xk x * eqN (i + 1) xs x =
      (1 - xk i - xs i + xk i * xs i) * ∑ x ∈ range m, eqN i xk x * eqN i xs x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_range.1 hx
  rw [eqN_low _ _ _ (by omega), eqN_low _ _ _ (by omega)]; ring

theorem sum_high (i m : ℕ) (hm : m ≤ 2 ^ i) (xk xs : ℕ → R) :
    ∑ x ∈ range (2 ^ i + m), eqN (i + 1) xk x * eqN (i + 1) xs x =
      (1 - xk i - xs i + xk i * xs i) * ∑ x ∈ range (2 ^ i), eqN i xk x * eqN i xs x +
        xk i * xs i * ∑ x ∈ range m, eqN i xk x * eqN i xs x := by
  rw [Finset.sum_range_add, sum_low i _ le_rfl]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_range.1 hx
  rw [eqN_high _ _ _ (by omega), eqN_high _ _ _ (by omega)]; ring

theorem indexRun_eq (xk xs : ℕ → R) (s : ℕ) : ∀ i, indexRun xk xs s i =
    (∑ x ∈ range (s % 2 ^ i), eqN i xk x * eqN i xs x, ∑ x ∈ range (2 ^ i), eqN i xk x * eqN i xs x)
  | 0 => by simp [indexRun, eqN, Nat.mod_one]
  | i + 1 => by
    have hlt : s % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
    have hmod : s % 2 ^ (i + 1) = s % 2 ^ i + 2 ^ i * (s / 2 ^ i % 2) := by rw [pow_succ, Nat.mod_mul]
    simp only [indexRun, indexRun_eq xk xs s i]
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by rw [pow_succ]; ring, sum_high i _ le_rfl]
    refine Prod.ext ?_ rfl
    rw [show 2 ^ i + 2 ^ i = 2 ^ (i + 1) by rw [pow_succ]; ring, hmod, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ i) with h | h
    · simp only [h, Nat.mul_zero, Nat.add_zero]
      rw [sum_low i _ hlt.le]; simp
    · simp only [h, Nat.mul_one]
      rw [Nat.add_comm, sum_high i _ hlt.le]; simp

theorem index_sum : IndexSum := by
  intro R _ n s xk xs hs
  rw [indexRun_eq]
  rcases Nat.lt_or_eq_of_le hs with h | rfl
  · rw [Nat.testBit_eq_false_of_lt h, Nat.mod_eq_of_lt h]; simp
  · rw [Nat.testBit_two_pow_self, Nat.mod_self]; simp

end Aggregate.Circuit.Unregistered.Lg

namespace Aggregate.Circuit.Unregistered

theorem lg_all : LgStmt := ⟨Lg.lg_weights_all, Lg.index_sum⟩

end Aggregate.Circuit.Unregistered
