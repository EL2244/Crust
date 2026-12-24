import Gyre.Band.Proof.LawClear
/-! # Controls: each part of the band is needed, and so is the width of the masks

Each control names one coefficient on which a looser rule gives a false verdict. The twins that pass are
`inside_of_not_mem` and `verdict_of_not_mem`. -/
noncomputable section
namespace Gyre.Band
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add parts)
open Gyre.Online (offset View Short pass cOf ctOf kappa viewOf lowOf passOut Bounds bounds Facts scaled rounded offset_range lift_eq
  scale_modq_apply law_bind law_sample law_pure law_map law_draw challengeOf_fixed)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- With no test at the greatest mask, a coefficient of the response passes in public and fails once unmasked. -/
theorem low_end_needed : ∃ (x : ℤ) (a : Fin 32768), Inside x ∧ ¬ Inside (x - 8 * a.val) :=
  ⟨1568, 1, by simp [Inside, q], by simp [Inside, q]⟩
/-- With no band around the cut of a hint, both ends pass the test on norms, and the public hint is not the true one. -/
theorem hint_band_needed (d : Fq) : ∃ (w : ZMod 16) (e x : ℤ) (a : Fin 8192), |e| ≤ 200704 ∧
    verdict d w e (x - 16 * 8191) ≠ none ∧ verdict d w e x = some true ∧ verdict d w e (x - 16 * a.val) = some false := by
  have := offset_range d
  refine ⟨0, 200000, 5180304, 1, by norm_num, Option.ne_none_iff_exists'.2 ⟨false, ?_⟩, ?_, ?_⟩ <;>
    simp only [verdict_some, lowPart, Hints, ZMod.val_zero, abs_lt, q, Nat.cast_ofNat, if_true, Bool.false_eq_true,
      false_iff, true_iff, Fin.val_one] <;> omega
/-- The cell of `w₁ = 0` is one value wider: at `r + e = -γ₂` it takes no hint, where every other cell takes one. -/
theorem cell_zero : ¬ Hints 0 (-261888) ∧ Hints 1 (-261888) := by
  simp only [Hints, if_true, show (1 : ZMod 16) ≠ 0 by decide, if_false]; omega
/-- With no range test in `fit`, a response that the stock signer accepts wraps into the window and reads back as another. -/
theorem range_needed : ∃ z : ℤ, |z| < 524288 - 196 ∧ Inside ((8 * (z + 523776) : ℤ) : Fq).val ∧
    (((((8 * (z + 523776) : ℤ) : Fq).val / 8 : ℕ) : ℤ) : Fq) - 523776 ≠ z := by
  have e : (((8 * (-524000 + 523776) : ℤ) : Fq).val : ℤ) = 8378625 :=
    val_of_int (by push_cast; linear_combination -q_zero) (by norm_num) (by norm_num)
  refine ⟨-524000, by norm_num, by rw [e]; simp [Inside, q], fun h => ?_⟩
  rw [show ((((8 * (-524000 + 523776) : ℤ) : Fq).val / 8 : ℕ) : ℤ) = 1047328 by omega] at h
  have : ((1047328 - 523776 : ℤ) : Fq) = (-524000 : ℤ) := by push_cast at h ⊢; exact h
  have := dvd_of_cast this
  omega

/-! ## The count of entropy -/
/-- After 120 masks have opened, at any places, the shut masks still have `2^1300` times more values than `R_q^6`. -/
theorem entropy : q ^ 1536 * Nat.choose 2816 120 * 2 ^ 1300 < 2 ^ (15 * 1280 + 13 * 1536 - 15 * 120) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
/-- With masks of 13 and 13 bits, a band of 80 already leaves too few. -/
theorem entropy_narrow : 2 ^ (13 * 1280 + 13 * 1536 - 13 * 80) < q ^ 1536 * Nat.choose 2816 80 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
/-- With no cap, a band of 300 coefficients of the response leaves too few at the true widths. -/
theorem entropy_uncapped : 2 ^ (15 * 1280 + 13 * 1536 - 15 * 300) < q ^ 1536 := by decide +kernel
end Gyre.Band
