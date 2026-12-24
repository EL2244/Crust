import Graupel.Proof.HeadLabelBits
import Graupel.Proof.HeadSpec
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real
namespace Label

theorem tt_eq : (P4 : ℝ) = 349707832321 := by norm_num
theorem weight_eq : weight 0 = 174853916161 ∧ (∀ j < 10, 0 < j → weight j * 2 ^ (j + 1) = 349707832320) ∧
    weight 10 = 170755778 ∧ weight 11 = 85377889 := by decide +kernel

theorem first_ten (k : ℕ) : ∏ j ∈ range 10, |cos (angleOf k * weight j / 2)| =
    ∏ j ∈ range 10, |cos ((k * π - π * k / P4) / 2 ^ (j + 1))| := by
  refine prod_congr rfl fun j hj => ?_
  rcases j.eq_zero_or_pos with rfl | h
  · rw [show angleOf k * weight 0 / 2 = k * π - (k * π - π * k / P4) / 2 ^ (0 + 1) by
      rw [angleOf, weight_eq.1, tt_eq]; push_cast; ring, cos_nat_mul_pi_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · have e : (weight j : ℝ) * 2 ^ (j + 1) = 349707832320 := by exact_mod_cast weight_eq.2.1 j (mem_range.1 hj) h
    rw [← eq_div_iff (by positivity)] at e
    rw [e, angleOf, tt_eq]; congr 2; ring

theorem sin_ge {t d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ t) (h2 : t ≤ 1 - d) : 2 * d ≤ sin (π * t) := by
  have key (u : ℝ) (a : d ≤ u) (b : u ≤ 1 / 2) : 2 * d ≤ sin (π * u) := by
    have := mul_le_sin (x := π * u) (mul_nonneg pi_pos.le (h0.trans a)) (by nlinarith [pi_pos])
    rw [show 2 / π * (π * u) = 2 * u by field_simp] at this
    linarith
  rcases le_total t (1 / 2) with h | h
  · exact key t h1 h
  · rw [← sin_pi_sub, show π - π * t = π * (1 - t) by ring]; exact key _ (by linarith) (by linarith)

theorem step_le {k : ℕ} (h0 : 0 < k) (h1 : k ≤ 1770) :
    π * k / P4 ≤ ((if k = 1024 then 1024 else 1) * (1001 / 1000) - 1) * |sin ((k * π - π * k / P4) / 2 ^ 10)| := by
  have hk : (k : ℝ) ≤ 1770 := by exact_mod_cast h1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have small : π * k ≤ 5561 := by nlinarith [pi_lt_d4, pi_pos]
  rw [tt_eq]
  rcases lt_trichotomy k 1024 with h | rfl | h
  · have hk1 : (k : ℝ) ≤ 1023 := by exact_mod_cast Nat.le_of_lt_succ h
    have := sin_ge (t := k * (349707832320 / 349707832321 / 1024)) (d := 1 / 2048) (by norm_num) (by linarith) (by linarith)
    rw [if_neg h.ne, show (k * π - π * k / 349707832321) / 2 ^ 10 = π * (k * (349707832320 / 349707832321 / 1024)) by ring]
    linarith [le_abs_self (sin (π * (k * (349707832320 / 349707832321 / 1024))))]
  · have := sin_ge_sub_cube (x := π / 349707832321) (by positivity)
    rw [if_pos rfl, show (((1024 : ℕ) : ℝ) * π - π * (1024 : ℕ) / 349707832321) / 2 ^ 10 = π - π / 349707832321 by
      push_cast; ring, sin_pi_sub]
    have h3 : π ^ 3 ≤ 16 * π := by nlinarith [pi_le_four, pi_pos, mul_pos pi_pos pi_pos]
    rw [div_pow] at this
    push_cast
    linarith [le_abs_self (sin (π / 349707832321)), pi_pos]
  · have hk1 : (1025 : ℝ) ≤ k := by exact_mod_cast h
    have := sin_ge (t := k * (349707832320 / 349707832321 / 1024) - 1) (d := 1 / 2048) (by norm_num) (by linarith) (by linarith)
    rw [if_neg h.ne', show (k * π - π * k / 349707832321) / 2 ^ 10 =
      π * (k * (349707832320 / 349707832321 / 1024) - 1) + π by ring, sin_add_pi, abs_neg]
    linarith [le_abs_self (sin (π * (k * (349707832320 / 349707832321 / 1024) - 1)))]
end Label
open Graupel.Proof.Head.Label

theorem mask_ok : Mask := fun k h0 h1 => by
  have hk : (k : ℝ) ≤ 1770 := by exact_mod_cast h1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have step := step_le h0 h1
  have A := abs_sin_eq (k * π - π * k / P4) 10
  have B := abs_sin_eq ((k * π - π * k / P4) / 2 ^ 10 + π * k / P4) 2
  have hx : 0 < π * k / 4096 := by positivity
  have hx1 : π * k / 4096 ≤ 1.36 := by nlinarith [pi_lt_d4, pi_pos]
  have he : 0 < π * k / P4 := by rw [tt_eq]; positivity
  have C : π * k / 4096 * (1 - (π * k / 4096) ^ 2 / 6) ≤ |sin (((k * π - π * k / P4) / 2 ^ 10 + π * k / P4) / 2 ^ 2)| := by
    refine le_trans (le_of_eq (by ring)) ((sin_ge_sub_cube hx.le).trans (le_trans ?_ (le_abs_self _)))
    refine sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ?_ ?_ <;> rw [tt_eq] <;> nlinarith [pi_pos]
  have D := abs_sin_sub_sin_le ((k * π - π * k / P4) / 2 ^ 10 + π * k / P4) ((k * π - π * k / P4) / 2 ^ 10)
  rw [add_sub_cancel_left, abs_of_pos he] at D
  have D' := abs_sub_abs_le_abs_sub (sin ((k * π - π * k / P4) / 2 ^ 10 + π * k / P4)) (sin ((k * π - π * k / P4) / 2 ^ 10))
  have E : |sin (k * π - π * k / P4)| ≤ π * k / P4 := by
    rw [sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_sin_le_abs.trans (abs_of_pos he).le
  have last : ∏ j ∈ range 2, |cos (((k * π - π * k / P4) / 2 ^ 10 + π * k / P4) / 2 ^ (j + 1))| =
      |cos (angleOf k * weight 10 / 2)| * |cos (angleOf k * weight 11 / 2)| := by
    rw [prod_range_succ, prod_range_one, weight_eq.2.2.1, weight_eq.2.2.2, angleOf, tt_eq]
    congr 3 <;> push_cast <;> ring
  rw [norm_maskHat, prod_range_succ, prod_range_succ, first_ten, mul_assoc, ← last]
  have hc : 0 < 1 - (π * k / 4096) ^ 2 / 6 := by nlinarith
  have hN : 0 ≤ ∏ j ∈ range 10, |cos ((k * π - π * k / P4) / 2 ^ (j + 1))| := prod_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ ∏ j ∈ range 2, |cos (((k * π - π * k / P4) / 2 ^ 10 + π * k / P4) / 2 ^ (j + 1))| :=
    prod_nonneg fun _ _ => abs_nonneg _
  have ex : π * k / 4096 = π * k / P4 * P4 / 4096 := by rw [tt_eq]; ring
  have ht : (0 : ℝ) < P4 := by rw [tt_eq]; norm_num
  rw [le_div_iff₀ (mul_pos hc ht)]
  generalize (if k = 1024 then 1024 else 1 : ℝ) * (1001 / 1000) = ρ at *
  generalize 1 - (π * k / 4096) ^ 2 / 6 = c at *
  generalize ∏ j ∈ range 10, |cos ((k * π - π * k / P4) / 2 ^ (j + 1))| = N at *
  generalize ∏ j ∈ range 2, |cos (((k * π - π * k / P4) / 2 ^ 10 + π * k / P4) / 2 ^ (j + 1))| = M at *
  have hs := abs_nonneg (sin ((k * π - π * k / P4) / 2 ^ 10))
  generalize |sin ((k * π - π * k / P4) / 2 ^ 10)| = s at *
  rw [ex] at C
  generalize π * k / P4 = e at *
  have hs' : 0 < s := hs.lt_of_ne (by rintro rfl; linarith)
  have F : 4 * (e * P4 / 4096 * c) * M ≤ ρ * s := by nlinarith [mul_le_mul_of_nonneg_right C hM]
  have G := mul_le_mul (show 2 ^ 10 * s * N ≤ e by linarith) F (by positivity) he.le
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (G.trans_eq ?_)) (mul_pos he hs') <;> ring
end Graupel.Proof.Head
