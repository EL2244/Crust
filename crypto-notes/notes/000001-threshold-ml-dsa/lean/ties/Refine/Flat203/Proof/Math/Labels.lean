import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
/-! # Numbers packed at a fixed width are read back -/
namespace Refine.Flat203.Reg
open Finset

theorem ofDigits_words (B S : ℕ) : ∀ m, Nat.ofDigits B ((List.range m).map fun a => S / B ^ a % B) = S % B ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ofDigits_words B S m, Nat.mod_pow_succ]
    simp

theorem packed_digit (f : ℕ → ℕ) (n : ℕ) : ∀ k, (∀ j < k, f j < 2 ^ n) → ∑ j ∈ range k, f j * 2 ^ (n * j) < 2 ^ (n * k) ∧
    ∀ i < k, (∑ j ∈ range k, f j * 2 ^ (n * j)) / 2 ^ (n * i) % 2 ^ n = f i
  | 0, _ => ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, h => by
    obtain ⟨h1, h2⟩ := packed_digit f n k fun j hj => h j (by omega)
    have hk := h k (by omega)
    rw [sum_range_succ]
    refine ⟨?_, fun i hi => ?_⟩
    · have : (f k + 1) * 2 ^ (n * k) ≤ 2 ^ n * 2 ^ (n * k) := Nat.mul_le_mul_right _ hk
      rw [Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (n * k))]
      rw [Nat.add_mul] at this
      omega
    · by_cases e : i = k
      · rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, Nat.zero_add, Nat.mod_eq_of_lt hk]
      · obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - (i + 1), by omega⟩
        rw [show f (i + 1 + d) * 2 ^ (n * (i + 1 + d)) = f (i + 1 + d) * 2 ^ (n * d) * 2 ^ n * 2 ^ (n * i) by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right, h2 i (by omega)]

end Refine.Flat203.Reg
