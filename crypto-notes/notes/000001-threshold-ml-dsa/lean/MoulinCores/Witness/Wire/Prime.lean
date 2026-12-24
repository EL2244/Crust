import MoulinCores.Statement.Numbers
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! # The modulus of the test is prime -/
namespace MoulinCores.Wire.Witness
open Common

/-- **`P = 330 · 2^17 · q + 1` is prime.** The number 7 has the order `P - 1`. -/
theorem prime_prime : Nat.Prime prime := by
  have e : prime = 362484545617921 := by norm_num
  rw [e]
  refine lucas_primality _ (7 : ZMod 362484545617921) (by reduce_mod_char) fun r hr hd => ?_
  have f : 362484545617921 - 1 = 2 ^ 18 * 3 * 5 * 11 * 8380417 := by norm_num
  rw [f] at hd
  have : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 11 ∨ r = 8380417 := by
    simp only [hr.dvd_mul, or_assoc] at hd
    rcases hd with h | h | h | h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h))
    · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h)))
    · exact .inr (.inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_eleven).1 h))))
    · exact .inr (.inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h))))
  rcases this with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

instance : Fact (Nat.Prime prime) := ⟨prime_prime⟩

end MoulinCores.Wire.Witness
