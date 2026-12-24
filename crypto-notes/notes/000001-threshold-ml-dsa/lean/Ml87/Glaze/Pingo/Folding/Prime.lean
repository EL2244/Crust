import Common.Oracle
import Ml87.Common.Dist
import Mathlib.NumberTheory.LucasPrimality
-- A copy of `Pingo.Folding.Prime`, cut to what is used here, with no constant changed.
/-! # Powers modulo a number by squaring, for proofs alone -/
namespace Pingo.Folding

/-- `a ^ e` modulo `p` by squaring, for `e < 2 ^ t`. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | t + 1, e => if e % 2 = 1 then power p a t (e / 2) ^ 2 * a % p else power p a t (e / 2) ^ 2 % p

theorem power_eq (p a : ℕ) : ∀ t e, e < 2 ^ t → power p a t e = a ^ e % p
  | 0, e, h => by obtain rfl : e = 0 := by simpa using h
                  simp [power]
  | t + 1, e, h => by
    have ih := power_eq p a t (e / 2) (by rw [pow_succ] at h; omega)
    have he : e = e / 2 * 2 + e % 2 := by omega
    rw [power, ih]
    split_ifs with o
    · conv_rhs => rw [he, o, pow_succ, pow_mul]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    · have z : e % 2 = 0 := by omega
      conv_rhs => rw [he, z, add_zero, pow_mul]
      rw [← Nat.pow_mod]

end Pingo.Folding
