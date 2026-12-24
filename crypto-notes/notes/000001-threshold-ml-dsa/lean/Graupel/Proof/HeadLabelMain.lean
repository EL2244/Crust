import Graupel.Proof.HeadLabelGap
import Graupel.Proof.HeadLabelSums
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real Mldsa.LawG.VG
open Graupel.Proof.Plan (Labels)
open Graupel.Proof.Gate (bounds)
open Graupel.Rejection.Abstract (rho)
namespace Label
variable (hF : Fall) (hC : Coin) (hM : Mask)
include hF hC hM

theorem low_le (k : Fin 1770) : ‖lowBand.coeff k‖ ≤ size (k.val + 1) * exp (-(1977 / 10 ^ 8 * ((k.val + 1 : ℕ) : ℝ) ^ 2)) :=
  norm_low k ▸ label_le hF hC hM k.val.succ_pos k.2

theorem damped (y : ℝ) : |lowBand.eval P4 bandDamping y| ≤ 1 / 2 ^ 35 := by
  refine (eval_le damped_sum (fun k => ?_) y).trans_eq (by norm_num)
  have a := low_le hF hC hM k
  have b := damping_le k
  have s : (0 : ℝ) ≤ size (k.val + 1) := size_nonneg hF hC hM k.val.succ_pos k.2
  generalize k.val + 1 = n at *
  have c : exp (-(1977 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ drop (1977 / 10 ^ 8 * n ^ 2) :=
    exp_le_drop (by positivity) (by push_cast; exact le_rfl)
  rw [dampedTerm]
  push_cast
  exact mul_le_mul (a.trans (mul_le_mul_of_nonneg_left c s)) b (norm_nonneg _) (mul_nonneg s ((exp_pos _).le.trans c))

theorem sharp {c v : ℝ} (h : v ≤ (1 - rho ^ 2) * natScale ^ 2 * (1 + bounds c 1) ^ 2 * shiftCap ^ 2 / rho ^ 2) (y : ℝ) :
    |lowBand.eval P4 (fun k => dec P4 (lowBand.freq k) v) y| ≤ 3 / 2 ^ 35 := by
  refine (eval_le sharp_sum (fun k => ?_) y).trans_eq (by norm_num)
  have a := low_le hF hC hM k
  have b := dec_le k h
  have s : (0 : ℝ) ≤ size (k.val + 1) := size_nonneg hF hC hM k.val.succ_pos k.2
  have top : ((k.val + 1 : ℕ) : ℝ) ≤ 1770 := by exact_mod_cast k.2
  generalize k.val + 1 = n at *
  have c : exp (26 / 10 ^ 8 * (n : ℝ) ^ 2) ≤ 1 / (1 - 26 / 10 ^ 8 * (n : ℝ) ^ 2) :=
    exp_bound_div_one_sub_of_interval (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  rw [sharpTerm]
  push_cast
  refine (mul_le_mul a b (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.2 (by linarith)).trans c) s

theorem squares {c b2 r : ℝ} (h0 : 0 ≤ b2) (h1 : b2 ≤ shiftCap ^ 2) (h2 : |r| ≤ bounds c 2) :
    ∑ k : Fin 1770, ‖lowBand.coeff k * (Complex.exp (-(Complex.I * (bandAngle lowBand k * (natScale * (-(b2 / 2) - r)) : ℝ))) *
      Real.exp (-(bandAngle lowBand k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * b2) / 2)) - bandDamping k)‖ ^ 2 ≤
    2 * (1 - 1 / 2 ^ 35) * (45 / 10 ^ 14) ^ 2 := by
  refine (fin_le rest_sum fun k => ?_).trans_eq (by norm_num)
  have a := pow_le_pow_left₀ (norm_nonneg _) (low_le hF hC hM k) 2
  have b := gap_le k h0 h1 h2
  generalize k.val + 1 = n at *
  have c : exp (-(3954 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ drop (3954 / 10 ^ 8 * n ^ 2) :=
    exp_le_drop (by positivity) (by push_cast; exact le_rfl)
  rw [mul_pow, ← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(1977 / 10 ^ 8 * (n : ℝ) ^ 2) = -(3954 / 10 ^ 8 * (n : ℝ) ^ 2) by
    push_cast; ring] at a
  rw [norm_mul, mul_pow, restTerm]
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_max, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
  exact mul_le_mul (a.trans (mul_le_mul_of_nonneg_left c (sq_nonneg _))) b (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) ((exp_pos _).le.trans c))
omit hF hC hM

theorem weigh {t z g e : ℝ} (ht : 0 < t) (he : e < 1) (h : |z| ≤ e) :
    (1 + z) / t * ((g - z) / (1 + z)) ^ 2 ≤ 1 / (t * (1 - e)) * (g - z) ^ 2 := by
  have a : 1 - e ≤ 1 + z := by linarith [(abs_le.1 h).1]
  have b : 0 < 1 - e := sub_pos.2 he
  have c : 0 < 1 + z := b.trans_le a
  rw [show (1 + z) / t * ((g - z) / (1 + z)) ^ 2 = 1 / (t * (1 + z)) * (g - z) ^ 2 by field_simp]
  gcongr

theorem eval_sub (A d : Fin 1770 → ℂ) (y : ℝ) : lowBand.eval P4 A y - lowBand.eval P4 d y =
    ∑ k : Fin 1770, (lowBand.coeff k * (A k - d k) * cis (angleOf (k.val + 1) * y)).re := by
  rw [eval_low, eval_low, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [← Complex.sub_re, mul_sub, sub_mul]

theorem share (l : Fin P4) : bandDensity signingPlan lowBand bandDamping l = (1 + lowBand.eval P4 bandDamping l.val) / P4 := rfl

theorem rest_le (hS : MeanSquare) (A : Fin 1770 → ℂ) {e : ℝ} (he : e < 1) (h : ∀ y, |lowBand.eval P4 bandDamping y| ≤ e) :
    ∑ l : Fin P4, bandDensity signingPlan lowBand bandDamping l * ((lowBand.eval P4 A l.val - lowBand.eval P4 bandDamping l.val) /
      (1 + lowBand.eval P4 bandDamping l.val)) ^ 2 ≤ 1 / (P4 * (1 - e)) * (P4 / 2 * ∑ k, ‖lowBand.coeff k * (A k - bandDamping k)‖ ^ 2) := by
  have ht : (0 : ℝ) < P4 := by rw [tt_eq]; norm_num
  rw [← hS, mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [share, ← eval_sub]
  exact weigh ht he (h _)
end Label
open Graupel.Proof.Head.Label

theorem labels_of (hS : MeanSquare) (hF : Fall) (hC : Coin) (hM : Mask) (hB : Band) : Labels noiseChance lowBand bandDamping scale where
  band y := (values scale).2.2.1 ▸ hB y
  apart k h := by
    have a : (P4 : ℤ) ≤ k.val + 1 := Int.le_of_dvd (by omega) h
    have b : (P4 : ℤ) = 349707832321 := by norm_num
    have := k.2
    omega
  damped l := (values scale).2.2.2.1 ▸ damped hF hC hM l.val
  sharp v _ h y := sharp hF hC hM h y
  rest b2 r h0 h1 h2 := by
    refine (rest_le hS _ (by norm_num) (damped hF hC hM)).trans ?_
    rw [(values scale).2.2.2.2]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (squares hF hC hM h0 h1 h2) (by positivity))
      (by rw [tt_eq]; norm_num)).trans_eq ?_
    rw [tt_eq]; norm_num
end Graupel.Proof.Head
