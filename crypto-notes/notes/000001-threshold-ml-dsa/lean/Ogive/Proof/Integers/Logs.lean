import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Rational bounds on the logarithm of 2 and on two roots of 2 -/
namespace Ogive.Ints
open Real Finset

/-- Bounds on log 2, within 2^-328 of each other. -/
def ln2Lo : ℚ := 1516086673061041611146862018275894528944825139963778022190700522095716436847758042051661555557359957 / 2 ^ 330
def ln2Hi : ℚ := 1516086673061041611146862018275894528944825139963778022190700522095716436847758042051661555557359960 / 2 ^ 330
theorem ln2_mem : (ln2Lo : ℝ) ≤ log 2 ∧ log 2 ≤ (ln2Hi : ℝ) := by
  have z : |Real.log 2 - ∑ i ∈ range 331, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1)| ≤ 2⁻¹ ^ (331 + 1) / 2⁻¹ := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 331
    have e : Real.log (1 - 1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_half, one_div, abs_le] at h
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  have q : ln2Lo + 2⁻¹ ^ (331 + 1) / 2⁻¹ ≤ ∑ i ∈ range 331, (2⁻¹ : ℚ) ^ (i + 1) / (i + 1) ∧
      ∑ i ∈ range 331, (2⁻¹ : ℚ) ^ (i + 1) / (i + 1) + 2⁻¹ ^ (331 + 1) / 2⁻¹ ≤ ln2Hi := by decide +kernel
  have a := (Rat.cast_le (K := ℝ)).2 q.1
  have b := (Rat.cast_le (K := ℝ)).2 q.2
  push_cast at a b
  generalize (2⁻¹ : ℝ) ^ (331 + 1) / 2⁻¹ = e at *
  exact ⟨by linarith [(abs_le.1 z).1], by linarith [(abs_le.1 z).2]⟩
theorem ln2Lo_le : (ln2Lo : ℝ) ≤ log 2 := ln2_mem.1
theorem le_ln2Hi : log 2 ≤ (ln2Hi : ℝ) := ln2_mem.2
theorem ln2_close : 0 < ln2Lo ∧ ln2Hi - ln2Lo ≤ 1 / 2 ^ 328 := by decide +kernel
theorem ln2Lo_pos : (0 : ℝ) < ln2Lo := Rat.cast_pos.2 ln2_close.1

/-- Bounds on 2^(1/2^g) for g = 3 and g = 4, at a distance of 2^-210. -/
def rootLo (g : ℕ) : ℚ := (if g = 3 then 1794435443894696906553085655929476727122578992432346637067390729
  else 1718357268075363044554375194342484477290611734263170155061897749) / 2 ^ 210
def rootHi (g : ℕ) : ℚ := rootLo g + 1 / 2 ^ 210
theorem root_pow (g : ℕ) : ((2 : ℝ) ^ (1 / 2 ^ g : ℝ)) ^ 2 ^ g = 2 := by
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]
  push_cast
  rw [one_div_mul_cancel (by positivity), rpow_one]
theorem root_mem : ∀ g ∈ [3, 4], (rootLo g : ℝ) ≤ 2 ^ (1 / 2 ^ g : ℝ) ∧ (2 : ℝ) ^ (1 / 2 ^ g : ℝ) ≤ rootHi g := fun g m => by
  obtain ⟨h0, h1, h2⟩ := (by decide +kernel : ∀ g ∈ [3, 4], 0 ≤ rootHi g ∧ rootLo g ^ 2 ^ g ≤ 2 ∧ 2 ≤ rootHi g ^ 2 ^ g) g m
  have n : 2 ^ g ≠ 0 := by positivity
  exact ⟨le_of_pow_le_pow_left₀ n (by positivity) (by rw [root_pow]; exact_mod_cast h1),
    le_of_pow_le_pow_left₀ n (by exact_mod_cast h0) (by rw [root_pow]; exact_mod_cast h2)⟩
end Ogive.Ints
