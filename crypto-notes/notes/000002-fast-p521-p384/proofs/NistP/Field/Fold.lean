import NistP.Field.ReduceDefs
import NistP.Field.Limbs
import Mathlib.Data.Nat.ModEq

/-!
# Folding for a modulus `2^k - c`

Both primes and both group orders are of this form with a short `c`. The method is standard
(Menezes, van Oorschot, Vanstone, Handbook of Applied Cryptography, 14.47).
-/
namespace NistP.Limbs

/-- STATUS: If 2^k = c modulo m, replacing lo + 2^k hi by lo + c hi keeps the residue modulo m. -/
theorem fold_modEq {k c m : ℕ} (h : 2 ^ k ≡ c [MOD m]) (x : ℕ) : fold k c x ≡ x [MOD m] := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ k)]
  exact (Nat.ModEq.refl _).add (h.symm.mul_right _)

theorem two_pow_modEq_sub {k c : ℕ} (h : c ≤ 2 ^ k) : 2 ^ k ≡ c [MOD 2 ^ k - c] :=
  ((Nat.modEq_iff_dvd' h).2 dvd_rfl).symm

/-- STATUS: The bound of one fold: x ≤ X gives fold x ≤ 2^k - 1 + c ⌊X / 2^k⌋. -/
theorem fold_le (k c : ℕ) {x X : ℕ} (h : x ≤ X) : fold k c x ≤ foldBound k c X := by
  have h1 : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have h2 : c * (x / 2 ^ k) ≤ c * (X / 2 ^ k) := Nat.mul_le_mul_left _ (Nat.div_le_div_right h)
  unfold fold foldBound; omega

theorem fold_of_lt {k c x : ℕ} (h : x < 2 ^ k) : fold k c x = x := by
  simp [fold, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem fold_of_ge {k c x : ℕ} (h : 2 ^ k ≤ x) (h' : x < 2 * 2 ^ k) :
    fold k c x = x - 2 ^ k + c := by
  have hp : 0 < 2 ^ k := by positivity
  have h1 : x / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h2 := Nat.mod_add_div x (2 ^ k)
  rw [fold, h1] at *; omega

/-- STATUS: A value below 2^k + A with A + c ≤ 2^k folds to a value below 2^k: the carry of the
last fold cannot come again. -/
theorem fold_lt_two_pow {k c x A : ℕ} (h : x < 2 ^ k + A) (hA : A + c ≤ 2 ^ k) :
    fold k c x < 2 ^ k := by
  rcases lt_or_ge x (2 ^ k) with h1 | h1
  · rwa [fold_of_lt h1]
  · rw [fold_of_ge h1 (by omega)]; omega

theorem eq_mod_of_lt_two_mul {v r m : ℕ} (hr : r < m) (h : v = r ∨ v = r + m) : r = v % m := by
  rcases h with rfl | rfl
  · exact (Nat.mod_eq_of_lt hr).symm
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- STATUS: For m = 2^k - c and v < 2m, adding c and looking at bit k gives v mod m. -/
theorem canonAdd_spec {k c v : ℕ} (h : v < 2 * (2 ^ k - c)) : canonAdd k c v = v % (2 ^ k - c) := by
  have hp : 0 < 2 ^ k := by positivity
  simp only [canonAdd]
  split
  · rename_i h0
    have := (Nat.div_eq_zero_iff_lt hp).1 h0
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rename_i h0
    have h1 : ¬ v + c < 2 ^ k := fun h => h0 (Nat.div_eq_of_lt h)
    have h2 : (v + c) % 2 ^ k = v + c - 2 ^ k :=
      (eq_mod_of_lt_two_mul (by omega) (by omega)).symm
    rw [h2]
    exact eq_mod_of_lt_two_mul (by omega) (by omega)

/-- STATUS: Halving modulo an odd m: (x + m [x odd]) / 2, doubled, is x modulo m, and it is below m
if x is. -/
theorem halfMod_spec {m : ℕ} (hm : m % 2 = 1) (x : ℕ) :
    2 * halfMod m x ≡ x [MOD m] ∧ (x < m → halfMod m x < m) := by
  unfold halfMod
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · exact ⟨by rw [show 2 * ((x + 0 * m) / 2) = x by omega], by omega⟩
  · exact ⟨by rw [show 2 * ((x + 1 * m) / 2) = x + m by omega]; simp [Nat.ModEq], by omega⟩

/-- The form without a carry out of the top word: shift first, then add `(m + 1) / 2` if `x` is odd. -/
theorem halfMod_eq_shift {m : ℕ} (hm : m % 2 = 1) (x : ℕ) :
    halfMod m x = x / 2 + (x % 2) * ((m + 1) / 2) := by
  unfold halfMod
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> omega

example : fold 8 5 1000 = 247 ∧ 1000 % 251 = 247 := by decide
example : canonAdd 8 5 260 = 9 := by decide

end NistP.Limbs
