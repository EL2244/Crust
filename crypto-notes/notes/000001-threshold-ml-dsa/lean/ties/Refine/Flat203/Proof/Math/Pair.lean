import Aggregate.Registered.Statement.Rounds
/-! # A field of bits that lies in two words -/
namespace Refine.Flat203
open Finset Aggregate.Registered

theorem field_pair (w : ℕ → ℕ) (hw : ∀ j, w j < 2 ^ 64) (start : ℕ) : ∀ len ≤ 64,
    field w start len = (w (start / 64) + 2 ^ 64 * w (start / 64 + 1)) / 2 ^ (start % 64) % 2 ^ len
  | 0, _ => by simp [field, Nat.mod_one]
  | len + 1, h => by
    have ih := field_pair w hw start len (by omega)
    rw [field] at ih ⊢
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← pow_add, ← Nat.toNat_testBit, Nat.add_comm (w _),
      Nat.testBit_two_pow_mul_add _ (hw _)]
    congr 1
    by_cases c : start % 64 + len < 64
    · rw [if_pos c, show (start + len) / 64 = start / 64 by omega, show (start + len) % 64 = start % 64 + len by omega]
      cases (w (start / 64)).testBit (start % 64 + len) <;> simp
    · rw [if_neg c, show (start + len) / 64 = start / 64 + 1 by omega,
        show (start + len) % 64 = start % 64 + len - 64 by omega]
      cases (w (start / 64 + 1)).testBit (start % 64 + len - 64) <;> simp

theorem field_lt (w : ℕ → ℕ) (start : ℕ) : ∀ len, field w start len < 2 ^ len
  | 0 => by simp [field]
  | len + 1 => by
    have ih := field_lt w start len
    rw [field] at ih ⊢
    rw [sum_range_succ, pow_succ]
    split <;> omega

theorem field_congr {w w' : ℕ → ℕ} {start len : ℕ} (h : ∀ j, 64 * j < start + len → w j = w' j) :
    field w start len = field w' start len :=
  sum_congr rfl fun a ha => by rw [h _ (by have := mem_range.1 ha; omega)]

/-- A sum of rising powers, taken from the top. -/
theorem horner_step {R : Type} [CommRing R] (γ : R) (p : ℕ → R) {n j : ℕ} (h : j < n) :
    (∑ i ∈ range j, γ ^ (i + 1) * p (n - j + i) + p (n - 1 - j)) * γ = ∑ i ∈ range (j + 1), γ ^ (i + 1) * p (n - (j + 1) + i) := by
  rw [sum_range_succ', add_mul, sum_mul, show n - (j + 1) + 0 = n - 1 - j by omega]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [show n - (j + 1) + (i + 1) = n - j + i by omega]; ring
  · ring

end Refine.Flat203
