import Graupel.Adaptive.Keygen.Statement.Made
/-! # Keys from the KEM: the size of the new terms -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Finset Common
set_option exponentiation.threshold 600
theorem sized : Sized := fun T N J loads E F c n K₀ _ _ κ A qH q qF qK M m' _ few _ f r a card e e' adv => by
  have small : (qK : ℝ) / 2 ^ 256 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast card ▸ few
  have sum := sum_le_card_nsmul univ _ a fun s _ => adv s
  have count : (#(univ : Finset (Slot N n)) : ℝ) = N ^ 2 * n := by simp [card_univ]; ring
  rw [nsmul_eq_mul, count] at sum
  simp only [kemTerms, size, card, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
/-- A power of 2 with one decimal place, between two whole powers. -/
theorem tenth {k : ℕ} {x : ℝ} (e : x = -(k + 1) + 0.1) : 1.07 / 2 ^ (k + 1) ≤ (2 : ℝ) ^ x := by
  have : (1.07 : ℝ) ≤ 2 ^ (0.1 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ (0.1 : ℝ)), ← Real.rpow_mul (by norm_num)]; norm_num
  rw [e, Real.rpow_add two_pos, Real.rpow_neg zero_le_two, show (k + 1 : ℝ) = (k + 1 : ℕ) by push_cast; rfl, Real.rpow_natCast, div_eq_inv_mul]
  gcongr
theorem sizes : Sizes := by
  have f : (2 : ℝ) ^ (-174.8 : ℝ) ≤ 1 / 2 ^ 174 := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have whole (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have r := whole 256; have a := whole 128
  simp only [Nat.cast_ofNat] at r a
  have f0 : (0 : ℝ) ≤ 2 ^ (-174.8 : ℝ) := by positivity
  refine ⟨le_trans ?_ (tenth (k := 125) (by norm_num)), le_trans ?_ (tenth (k := 113) (by norm_num)),
    le_trans ?_ (tenth (k := 106) (by norm_num)), le_trans ?_ (tenth (k := 93) (by norm_num))⟩ <;>
  simp only [size, RoundsKeyed.searches, r, a] <;> generalize (2 : ℝ) ^ (-174.8 : ℝ) = y at f f0 ⊢ <;> norm_num at f ⊢ <;> linarith
end Graupel.Adaptive.Keygen.Made
