import Refine.Ogive.Statement.Circuit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # The integers n_i are those of the formula -/
namespace Refine.Ogive.Circ

/-- A root r of one half between two neighbours a and a + 1 at 128 bits fixes the integer part of M r^i (1 - r). -/
theorem floor_mass {r : ℝ} {k a M i n : ℕ} (h0 : 0 ≤ r) (hr : r ^ k = 1 / 2) (hk : k ≠ 0) (lo : 2 * a ^ k ≤ (2 ^ 128) ^ k)
    (hi : (2 ^ 128) ^ k ≤ 2 * (a + 1) ^ k) (ha : a + 1 ≤ 2 ^ 128) (h1 : n * (2 ^ 128) ^ (i + 1) ≤ M * a ^ i * (2 ^ 128 - (a + 1)))
    (h2 : M * (a + 1) ^ i * (2 ^ 128 - a) < (n + 1) * (2 ^ 128) ^ (i + 1)) : ⌊(M : ℝ) * r ^ i * (1 - r)⌋₊ = n := by
  generalize hS : 2 ^ 128 = S at *
  have S0 : (0 : ℝ) < S := by rw [← hS]; positivity
  have a0 : (0 : ℝ) ≤ a := by positivity
  have l : (a : ℝ) ≤ r * S := by
    refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
    rw [mul_pow, hr]
    have : (2 * (a : ℝ) ^ k) ≤ S ^ k := by exact_mod_cast lo
    linarith
  have u : r * S ≤ a + 1 := by
    refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
    rw [mul_pow, hr]
    have : (S : ℝ) ^ k ≤ 2 * (a + 1) ^ k := by exact_mod_cast hi
    linarith
  have ha' : (a : ℝ) + 1 ≤ S := by exact_mod_cast ha
  have e : (M : ℝ) * r ^ i * (1 - r) * S ^ (i + 1) = M * (r * S) ^ i * (S - r * S) := by ring
  have k1 : (n : ℝ) * S ^ (i + 1) ≤ M * a ^ i * (S - (a + 1)) := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast [Nat.cast_sub ha] at this
    exact this
  have k2 : (M : ℝ) * (a + 1) ^ i * (S - a) < (n + 1) * S ^ (i + 1) := by
    have := (Nat.cast_lt (α := ℝ)).2 h2
    push_cast [Nat.cast_sub (Nat.le_of_succ_le ha)] at this
    exact this
  have low : (n : ℝ) ≤ M * r ^ i * (1 - r) := by
    refine le_of_mul_le_mul_right (k1.trans ?_) (pow_pos S0 (i + 1))
    rw [e]; gcongr
  have high : M * r ^ i * (1 - r) < (n : ℝ) + 1 := by
    refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ k2) (pow_pos S0 (i + 1)).le
    rw [e]; gcongr; linarith
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans low)).2 ⟨low, high⟩
/-- The root at 128 bits. -/
def root (g : ℕ) : ℕ := if g = 3 then 312040306297756043528438546211487503610 else 325855510927366467338765757798166302659
theorem massed : Massed := fun g hg i hi => by
  have h : ∀ g ∈ [3, 4], (2 * root g ^ 2 ^ g ≤ (2 ^ 128) ^ 2 ^ g ∧ (2 ^ 128) ^ 2 ^ g ≤ 2 * (root g + 1) ^ 2 ^ g ∧ root g + 1 ≤ 2 ^ 128) ∧
      ∀ i < 2 ^ g, (masses g)[i]! * (2 ^ 128) ^ (i + 1) ≤ 2 ^ (81 + g) * root g ^ i * (2 ^ 128 - (root g + 1)) ∧
        2 ^ (81 + g) * (root g + 1) ^ i * (2 ^ 128 - root g) < ((masses g)[i]! + 1) * (2 ^ 128) ^ (i + 1) := by decide +kernel
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h g hg
  have hr : ((2 : ℝ) ^ (-1 / 2 ^ g : ℝ)) ^ 2 ^ g = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-1 / 2 ^ g : ℝ) * ((2 ^ g : ℕ) : ℝ) = -1 by push_cast; field_simp,
      Real.rpow_neg_one]
    norm_num
  rw [← floor_mass (by positivity) hr (by positivity) h1 h2 h3 (h4 i hi).1 (h4 i hi).2, ← Real.rpow_natCast (2 ^ (-1 / 2 ^ g : ℝ)),
    ← Real.rpow_mul (by norm_num), show (-1 / 2 ^ g : ℝ) * i = -i / 2 ^ g by ring]
  push_cast
  rfl
end Refine.Ogive.Circ
