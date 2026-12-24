import Aggregate.Flat.Statement.DigestRing
/-! # Reduction modulo the prime of the digest -/
namespace Refine.Flat
open Aggregate.Flat (p)

theorem p_val : p = 2199021936641 := by decide
/-- One fold: the high part times the gap, and the low part. -/
def folded (u : ℕ) : ℕ := u / 2 ^ 41 * 1318911 + u % 2 ^ 41
theorem folded_mod (u : ℕ) : folded u % p = u % p := by
  have : u = folded u + p * (u / 2 ^ 41) := by
    have := Nat.div_add_mod u (2 ^ 41)
    rw [folded, p_val]
    generalize u / 2 ^ 41 = q at *
    generalize u % 2 ^ 41 = r at *
    omega
  conv_rhs => rw [this, Nat.add_mul_mod_self_left]
theorem folded_lt {u k c : ℕ} (h : u < 2 ^ (41 + k)) (hc : 2 ^ k * 1318911 + 2 ^ 41 ≤ c) : folded u < c := by
  have h1 : u / 2 ^ 41 < 2 ^ k := Nat.div_lt_of_lt_mul (pow_add 2 41 k ▸ h)
  have h2 : u % 2 ^ 41 < 2 ^ 41 := Nat.mod_lt _ (by positivity)
  have := Nat.mul_le_mul_right 1318911 h1.le
  rw [folded]; omega
theorem reduced {u : ℕ} (h : u < 2 * p) : u % p = if p ≤ u then u - p else u := by
  split
  · rw [Nat.mod_eq_sub_mod ‹_›, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

end Refine.Flat
