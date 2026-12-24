import MoulinTables.Statement.Numbers
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! # The modulus of the test is prime -/
namespace MoulinTables.Wire.Witness
open Common

/-- **`P = 60,392,640 q + 1` is prime.** The number 37 has the order `P - 1`. -/
theorem prime_prime : Nat.Prime prime := by
  have e : prime = 506115506930881 := by norm_num
  rw [e]
  refine lucas_primality _ (37 : ZMod 506115506930881) (by reduce_mod_char) fun r hr hd => ?_
  have f : 506115506930881 - 1 = 2 ^ 6 * 3 * 5 * 7 * 11 * 19 * 43 * 8380417 := by norm_num
  rw [f] at hd
  have : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 19 ∨ r = 43 ∨ r = 8380417 := by
    simp only [hr.dvd_mul, or_assoc] at hd
    have t {a : ℕ} (ha : a.Prime) (h : r ∣ a) : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 h
    rcases hd with h | h | h | h | h | h | h | h
    · exact .inl (t Nat.prime_two (hr.dvd_of_dvd_pow h))
    all_goals simp [t (by norm_num) h]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

instance : Fact (Nat.Prime prime) := ⟨prime_prime⟩

end MoulinTables.Wire.Witness
