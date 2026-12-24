import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
/-! # A field that is joined to a list of words -/
namespace Refine.Flat203.Reg

/-- Word a of the number S. -/
def digit (S a : ℕ) : ℕ := S / 2 ^ (64 * a) % 2 ^ 64

theorem digit_testBit (S a b : ℕ) : (digit S a).testBit b = (decide (b < 64) && S.testBit (64 * a + b)) := by
  rw [digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm b]
theorem digit_zero (a : ℕ) : digit 0 a = 0 := by simp [digit]
theorem digit_lt (S a : ℕ) : digit S a < 2 ^ 64 := Nat.mod_lt _ (by norm_num)

/-- A field x of at most 64 bits, placed at bit t above the bits of S, changes the words t / 64 and t / 64 + 1 alone. -/
theorem digit_put {S x t : ℕ} (hS : S < 2 ^ t) (hx : x < 2 ^ 64) (a : ℕ) : digit (S + x * 2 ^ t) a =
    if a = t / 64 then digit S a ||| x * 2 ^ (t % 64) % 2 ^ 64
    else if a = t / 64 + 1 then digit S a ||| x * 2 ^ (t % 64) / 2 ^ 64 % 2 ^ 64 else digit S a := by
  have e : S + x * 2 ^ t = S ||| x * 2 ^ t := by
    rw [Nat.mul_comm x, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hS, Nat.or_comm]
  have far : ∀ k, 64 ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) hk))
  rw [e]
  refine Nat.eq_of_testBit_eq fun b => ?_
  split_ifs with h1 h2 <;>
    simp only [digit_testBit, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow] <;>
    by_cases hb : b < 64 <;> simp only [hb, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
  · congr 1
    rw [show decide (t ≤ 64 * a + b) = decide (t % 64 ≤ b) from decide_eq_decide.2 (by omega)]
    by_cases c : t % 64 ≤ b
    · rw [show 64 * a + b - t = b - t % 64 by omega]
    · simp [c]
  · congr 1
    rw [show decide (t ≤ 64 * a + b) = decide (t % 64 ≤ b + 64) from decide_eq_decide.2 (by omega),
      show 64 * a + b - t = b + 64 - t % 64 by omega]
  · by_cases c : t ≤ 64 * a + b
    · rw [far _ (by omega)]; simp
    · simp [c]

end Refine.Flat203.Reg
