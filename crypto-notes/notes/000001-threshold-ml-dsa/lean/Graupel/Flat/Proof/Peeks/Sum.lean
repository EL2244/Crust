import Graupel.Proof.HeadMain
/-! # Flat Graupel: the mean square and the largest value of the low band of the noise plus the mask -/
open Graupel.Rejection
noncomputable section
namespace Graupel.Flat.Peeking
open Finset Real Mldsa.LawG.VG Graupel.Proof.Head Graupel.Proof.Head.Label

def squareTerm (k : ℕ) : ℚ :=
  4 * ((1 / 10 ^ 18 + 1082 / 1000 * (1 / (1 + (11337 / 10000 * k) ^ 2))) * drop (3954 / 10 ^ 8 * k ^ 2) *
    ((if k = 1024 then 1024 else 1) * (1001 / 1000) / ((1 - (31416 / 10000 * k / 4096) ^ 2 / 6) * 769 ^ 4)) ^ 2)
theorem square_sum : check squareTerm 1770 (387 / 100 / 769 ^ 8) = true := by decide +kernel

theorem zed_sq (k : ℕ) : ‖zed k‖ ^ 2 ≤ 1 / (1 + (11337 / 10000 * k : ℝ) ^ 2) := by
  have a := (omega_sq k).1
  rw [zed, norm_inv, inv_pow, one_div]
  refine inv_anti₀ (by positivity) ?_
  generalize angleOf k * natScale = w at a
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  linarith

theorem coin_sq {k : ℕ} (h1 : k ≤ 1770) :
    ‖coinTransform (angleOf k)‖ ^ 2 ≤ 1 / 10 ^ 18 + 1082 / 1000 * (1 / (1 + (11337 / 10000 * k : ℝ) ^ 2)) := by
  have a := norm_le_norm_sub_add (coinTransform (angleOf k)) (zed k * poly beta (zed k))
  have b := Proof.Head.coin k h1
  have c : lattice k ≤ 3 / 100 :=
    (lattice_le h1).trans (by have := (Rat.cast_le (K := ℝ)).2 grid_last; push_cast at this; exact this)
  have d := mul_le_mul_of_nonneg_left (poly_le (zed_le_one k)) (norm_nonneg (zed k))
  have e := mul_le_mul_of_nonneg_left c (norm_nonneg (zed k))
  have f := zed_sq k
  have g := zed_le_one k
  have z := norm_nonneg (zed k)
  rw [norm_mul] at a
  have h : ‖coinTransform (angleOf k)‖ ≤ 3 / 10 ^ 19 + 10401 / 10000 * ‖zed k‖ := by linarith
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith

theorem coeff_sq (k : Fin 1770) : ‖lowBand.coeff k‖ ^ 2 ≤ squareTerm (k.val + 1) := by
  rw [norm_low]
  have h1 : k.val + 1 ≤ 1770 := k.2
  have h0 : 0 < k.val + 1 := k.val.succ_pos
  generalize k.val + 1 = n at *
  have hk : (n : ℝ) ≤ 1770 := by exact_mod_cast h1
  have hk0 : (0 : ℝ) < n := by exact_mod_cast h0
  have hJ : (0 : ℝ) ≤ if n = 1024 then 1024 else 1 := by split_ifs <;> norm_num
  have ht : (0 : ℝ) < P4 := by rw [tt_eq]; norm_num
  have hx : (π * n / 4096) ^ 2 ≤ (31416 / 10000 * n / 4096 : ℝ) ^ 2 := by
    have := pi_lt_d4; gcongr; linarith
  have hc : (0 : ℝ) < 1 - (31416 / 10000 * n / 4096) ^ 2 / 6 := by nlinarith
  have m : ‖maskTransform (angleOf n)‖ ≤
      (if n = 1024 then 1024 else 1) * (1001 / 1000) / ((1 - (31416 / 10000 * n / 4096) ^ 2 / 6) * P4) :=
    (mask_ok n h0 h1).trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hc ht) (by gcongr))
  have s := pow_le_pow_left₀ (abs_nonneg _) (fall n h1) 2
  rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(1977 / 10 ^ 8 * (n : ℝ) ^ 2) = -(3954 / 10 ^ 8 * (n : ℝ) ^ 2) by
    push_cast; ring] at s
  have c : exp (-(3954 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ drop (3954 / 10 ^ 8 * n ^ 2) :=
    exp_le_drop (by positivity) (by push_cast; exact le_rfl)
  have p := mul_le_mul (mul_le_mul (coin_sq h1) (s.trans c) (sq_nonneg _) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) m 2) (sq_nonneg _) (mul_nonneg (by positivity) ((exp_pos _).le.trans c))
  rw [valueTransform, norm_mul, norm_mul, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    mul_pow, mul_pow, squareTerm]
  refine (mul_le_mul_of_nonneg_left p (by norm_num)).trans_eq ?_
  generalize drop _ = d
  rw [tt_eq]
  split_ifs <;> push_cast <;> norm_num

theorem band_square (z : ℤ) :
    ∑ l : Fin P4, lowBand.eval P4 (fun _ => 1) ((l.val + z : ℤ) : ℝ) ^ 2 ≤ P4 / 2 * (387 / 100 / 769 ^ 8) := by
  have e (l : Fin P4) : lowBand.eval P4 (fun _ => 1) ((l.val + z : ℤ) : ℝ) = ∑ k : Fin 1770,
      (lowBand.coeff k * cis (angleOf (k.val + 1) * z) * cis (angleOf (k.val + 1) * l.val)).re := by
    rw [eval_low]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_one, mul_assoc, cis, cis, cis, ← Complex.exp_add]
    congr 3
    push_cast; ring
  have s := fin_le square_sum (f := fun k : Fin 1770 => ‖lowBand.coeff k * cis (angleOf (k.val + 1) * z)‖ ^ 2) fun k => by
    rw [norm_mul, norm_cis, mul_one]; exact coeff_sq k
  rw [sum_congr rfl fun l _ => congrArg (· ^ 2) (e l), meanSquare]
  exact mul_le_mul_of_nonneg_left (s.trans_eq (by norm_num)) (by positivity)

theorem band_abs (y : ℝ) : |lowBand.eval P4 (fun _ => 1) y| ≤ 3 / 2 ^ 35 := by
  have h := sharp fall Proof.Head.coin mask_ok (c := 0) (v := 0) (by rw [rho_sq]; positivity) y
  simpa only [dec, mul_zero, zero_div, exp_zero, Complex.ofReal_one] using h

theorem band_near : Proof.Head.Band := band_of parts split cover
end Graupel.Flat.Peeking
