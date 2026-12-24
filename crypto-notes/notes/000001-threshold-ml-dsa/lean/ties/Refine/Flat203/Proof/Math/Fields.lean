import Aggregate.Registered.Statement.Rounds
/-! # A field of bits that may cross the end of a word -/
namespace Refine.Flat203.Reg
open Finset
open Aggregate.Registered (field)

theorem sum_bits (x : ℕ) : ∀ n, ∑ a ∈ range n, (if x.testBit a then 2 ^ a else 0) = x % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [sum_range_succ, sum_bits x n, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_two_eq_zero_or_one (x / 2 ^ n)
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
    · rw [h, Nat.mul_one]
    · rw [show x / 2 ^ n % 2 = 0 by omega, Nat.mul_zero]
theorem field_two (w : ℕ → ℕ) (start len : ℕ) (h : w (start / 64) < 2 ^ 64) (hl : len ≤ 64) :
    field w start len = (w (start / 64) + 2 ^ 64 * w (start / 64 + 1)) / 2 ^ (start % 64) % 2 ^ len := by
  rw [← sum_bits, field]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [Nat.testBit_div_two_pow, Nat.add_comm (w _), Nat.testBit_two_pow_mul_add _ h]
  split
  all_goals rename_i c
  all_goals split_ifs with c1 c2 c2 <;> first | rfl | skip
  all_goals first
    | (rw [show (start + a) / 64 = start / 64 by omega, show (start + a) % 64 = a + start % 64 by omega] at c; contradiction)
    | (rw [show (start + a) / 64 = start / 64 + 1 by omega, show (start + a) % 64 = a + start % 64 - 64 by omega] at c; contradiction)
theorem field_lt (w : ℕ → ℕ) (start : ℕ) : ∀ len, field w start len < 2 ^ len
  | 0 => by simp [field]
  | n + 1 => by
    have := field_lt w start n
    rw [field] at this ⊢
    rw [sum_range_succ, pow_succ]
    split <;> omega

end Refine.Flat203.Reg
