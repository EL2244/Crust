import Graupel.Proof.HeadLabelMask
import Graupel.Proof.HeadLabelTerms
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Label
open Finset Real Mldsa.LawG.VG

theorem omega_mem (k : ℕ) : 11337 / 10000 * k ≤ angleOf k * natScale ∧ angleOf k * natScale ≤ 11338 / 10000 * k := by
  have e : angleOf k * natScale = π * k * (2 * (93954437972059348050 / 1488938569) / 349707832321) := by
    rw [angleOf, tt_eq, natScale, natUnits]; push_cast; ring
  have := Nat.cast_nonneg (α := ℝ) k
  rw [e]; constructor <;> nlinarith [pi_gt_d6, pi_lt_d6]
theorem omega_nonneg (k : ℕ) : 0 ≤ angleOf k * natScale := le_trans (by positivity) (omega_mem k).1
theorem omega_sq (k : ℕ) : (11337 / 10000 * k : ℝ) ^ 2 ≤ (angleOf k * natScale) ^ 2 ∧ (angleOf k * natScale) ^ 2 ≤ (11338 / 10000 * k : ℝ) ^ 2 :=
  ⟨pow_le_pow_left₀ (by positivity) (omega_mem k).1 2, pow_le_pow_left₀ (omega_nonneg k) (omega_mem k).2 2⟩

theorem zed_le_one (k : ℕ) : ‖zed k‖ ≤ 1 := by
  rw [zed, norm_inv]
  refine inv_le_one_of_one_le₀ (le_trans ?_ (Complex.abs_re_le_norm _))
  generalize angleOf k * natScale = w
  simp
theorem zed_le {k : ℕ} (h : 0 < k) : ‖zed k‖ ≤ 1 / (11337 / 10000 * k) := by
  rw [zed, norm_inv, one_div]
  refine inv_anti₀ (by positivity) ((omega_mem k).1.trans (le_trans ?_ (Complex.abs_im_le_norm _)))
  generalize angleOf k * natScale = w
  simpa using le_abs_self w

theorem lattice_nonneg (k : ℕ) : 0 ≤ lattice k := by unfold lattice; positivity
theorem lattice_le {k m : ℕ} (h : k ≤ m) : lattice k ≤ grid m := by
  have hm : (angleOf k * natScale) ^ 2 ≤ (11338 / 10000 * m : ℝ) ^ 2 := (omega_sq k).2.trans (by gcongr)
  have one (a : ℚ) (ha : 0 ≤ a) : exp (-(a / (11 / 10 + (angleOf k * natScale) ^ 2))) ≤ drop (a / (11 / 10 + (11338 / 10000 * m) ^ 2)) := by
    refine exp_le_drop (by positivity) ?_
    push_cast
    exact div_le_div_of_nonneg_left (by exact_mod_cast ha) (by positivity) (by linarith)
  have h1 := one 19000000 (by norm_num)
  have h2 := one 34400000 (by norm_num)
  rw [Rat.cast_ofNat] at h1 h2
  rw [lattice, grid, Rat.cast_add, Rat.cast_mul, Rat.cast_mul]
  push_cast
  linarith

theorem beta_sum : ∑ j ∈ range 11, |co beta j| ≤ 101 / 100 := by decide +kernel
theorem poly_le {z : ℂ} (h : ‖z‖ ≤ 1) : ‖poly beta z‖ ≤ 101 / 100 := by
  have hs := (Rat.cast_le (K := ℝ)).2 beta_sum
  rw [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hs
  refine ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)).trans hs
  rw [norm_mul, norm_pow, Complex.norm_ratCast, Rat.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

theorem coin_le (hC : Coin) {k : ℕ} (h0 : 0 < k) (h1 : k ≤ 1770) :
    ‖coinTransform (angleOf k)‖ ≤ 105 / 100 * (1 / (11337 / 10000 * k)) := by
  have hk : (k : ℝ) ≤ 1770 := by exact_mod_cast h1
  have a := norm_le_norm_sub_add (coinTransform (angleOf k)) (zed k * poly beta (zed k))
  have b := hC k h1
  have c : lattice k ≤ 3 / 100 := (lattice_le h1).trans (by have := (Rat.cast_le (K := ℝ)).2 grid_last; push_cast at this; exact this)
  have d := mul_le_mul_of_nonneg_left (poly_le (zed_le_one k)) (norm_nonneg (zed k))
  have e := mul_le_mul_of_nonneg_left c (norm_nonneg (zed k))
  have f := zed_le h0
  have g : (1 : ℝ) / 2007 ≤ 1 / (11337 / 10000 * k) := one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [norm_mul] at a
  linarith

theorem size_eq (k : ℕ) : (size k : ℝ) = 21021 / 10000 * (if k = 1024 then 1024 else 1) /
    (11337 / 10000 * k * (1 - (31416 / 10000 * k / 4096) ^ 2 / 6) * P4) := by
  rw [size, tt_eq]; split_ifs <;> push_cast <;> norm_num

theorem label_le (hF : Fall) (hC : Coin) (hM : Mask) {k : ℕ} (h0 : 0 < k) (h1 : k ≤ 1770) :
    2 * ‖valueTransform k‖ ≤ size k * exp (-(1977 / 10 ^ 8 * (k : ℝ) ^ 2)) := by
  have hk : (k : ℝ) ≤ 1770 := by exact_mod_cast h1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
  have hJ : (0 : ℝ) ≤ if k = 1024 then 1024 else 1 := by split_ifs <;> norm_num
  have ht : (0 : ℝ) < P4 := by rw [tt_eq]; norm_num
  have hx : (π * k / 4096) ^ 2 ≤ (31416 / 10000 * k / 4096 : ℝ) ^ 2 := by
    have := pi_lt_d4; gcongr; linarith
  have hc : (0 : ℝ) < 1 - (31416 / 10000 * k / 4096) ^ 2 / 6 := by nlinarith
  have m : ‖maskTransform (angleOf k)‖ ≤ (if k = 1024 then 1024 else 1) * (1001 / 1000) / ((1 - (31416 / 10000 * k / 4096) ^ 2 / 6) * P4) :=
    (hM k h0 h1).trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hc ht) (by gcongr))
  have p := mul_le_mul (mul_le_mul (coin_le hC h0 h1) (hF k h1) (abs_nonneg _) (by positivity)) m (norm_nonneg _) (by positivity)
  rw [valueTransform, norm_mul, norm_mul, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, size_eq]
  refine (mul_le_mul_of_nonneg_left p zero_le_two).trans_eq ?_
  generalize 1 - (31416 / 10000 * k / 4096 : ℝ) ^ 2 / 6 = c at *
  field_simp
  norm_num

theorem size_nonneg (hF : Fall) (hC : Coin) (hM : Mask) {k : ℕ} (h0 : 0 < k) (h1 : k ≤ 1770) : (0 : ℝ) ≤ size k :=
  nonneg_of_mul_nonneg_left (le_trans (by positivity) (label_le hF hC hM h0 h1)) (exp_pos _)
end Graupel.Proof.Head.Label
