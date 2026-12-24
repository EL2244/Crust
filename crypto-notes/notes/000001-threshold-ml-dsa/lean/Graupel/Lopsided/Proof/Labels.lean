import Graupel.Lopsided.Proof.Facts
import Graupel.Proof.HeadMain
/-! # The low band of the opened value, and its dampings -/
noncomputable section
namespace Graupel.Lopsided.Label
open Finset Real Graupel.Rejection Mldsa.LawG.VG
open Graupel.Proof.Head hiding Band
open Graupel.Proof.Head.Four (squares_le hat_zero cis_add conj_cis norm_cis)
open Graupel.Proof.Head.Label (size drop check exp_le_drop fit_sq rho_sq fin_le gap_sq pow_le_exp weigh omega_mem omega_sq
  omega_nonneg label_le size_nonneg)
open Mldsa.LawG.VG.VgplanP (mask_gap)
open Graupel.Rejection.Abstract (rho)

section
open Graupel.Proof.Head.Four (tt_eq)
theorem masks_apart (y : ℤ) (i j : Fin (2 ^ signingPlan.maskBits))
    (e : y - signingPlan.maskOf i - signingPlan.offset ≡ y - signingPlan.maskOf j - signingPlan.offset [ZMOD P4]) : i = j := by
  have d : (349707832321 : ℤ) ∣ y - planMask j - signingPlan.offset - (y - planMask i - signingPlan.offset) := Int.modEq_iff_dvd.1 e
  have t : P4 = 349707832321 := tt_eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have := mask_gap h j.2; omega
  · exact h
  · have := mask_gap h i.2; omega
theorem masks_card : (#(univ : Finset (Fin (2 ^ signingPlan.maskBits))) : ℝ) = 4096 := by
  rw [card_univ, Fintype.card_fin]; show ((2 ^ 12 : ℕ) : ℝ) = _; norm_num

theorem chars_masks (k : ℕ) (y : ℤ) :
    ∑ l : Fin (2 ^ signingPlan.maskBits), cis (-(angleOf k * (y - signingPlan.maskOf l - signingPlan.offset : ℤ))) =
      4096 * (maskTransform (angleOf k) * cis (angleOf k * signingPlan.offset) * cis (-(angleOf k * y))) := by
  have card : (Fintype.card (Fin (2 ^ signingPlan.maskBits)) : ℂ) = 4096 := by
    rw [Fintype.card_fin]; show ((2 ^ 12 : ℕ) : ℂ) = _; norm_num
  rw [show maskTransform (angleOf k) = uniformMean fun i : Fin (2 ^ signingPlan.maskBits) =>
      cis (angleOf k * signingPlan.maskOf i) from rfl, uniformMean, card, mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by norm_num), sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [← cis_add, ← cis_add]; congr 1; push_cast; ring
theorem low_eval (y : ℤ) :
    lowBand.eval P4 (fun _ => 1) y = ∑ k ∈ range 1770, 2 * (valueTransform (k + 1) * cis (-(angleOf (k + 1) * y))).re := by
  rw [Band.eval, ← Fin.sum_univ_eq_sum_range fun k => 2 * (valueTransform (k + 1) * cis (-(angleOf (k + 1) * y))).re]
  refine sum_congr rfl fun k _ => ?_
  have e : Complex.exp (Complex.I * (2 * π * lowBand.freq k / P4 * (y : ℝ))) = cis (angleOf (k + 1) * y) := by
    rw [cis, angleOf, show lowBand.freq k = k.val + 1 from rfl]; push_cast; rfl
  rw [e, ← conj_cis, ← Complex.conj_re (valueTransform _ * _), map_mul, Complex.conj_conj, mul_one,
    show lowBand.coeff k = 2 * (starRingEnd ℂ) (valueTransform (k.val + 1)) from rfl, mul_assoc]
  simp
theorem band (y : ℤ) : |P4 * (∑ l, 1 / 2 ^ 12 * noiseChance (y - signingPlan.maskOf l - signingPlan.offset)) - 1 -
    lowBand.eval P4 (fun _ => 1) y| ≤ 1 / 2 ^ 51 := by
  obtain ⟨law, per, pos, one, coef⟩ := parts
  have h := split coinLaw _ univ (fun l : Fin (2 ^ signingPlan.maskBits) => y - signingPlan.maskOf l - signingPlan.offset) _ per
    (fun i _ j _ => masks_apart y i j) cover
  have e (k : ℕ) : 2 * (hat coinLaw k * smoothingTransform (angleOf k) * (4096 * (maskTransform (angleOf k) * cis (angleOf k * signingPlan.offset) *
      cis (-(angleOf k * y))))).re = 4096 * (2 * (valueTransform k * cis (-(angleOf k * y))).re) := by
    rw [coef, valueTransform, mul_left_comm _ (4096 : ℂ), ← Complex.ofReal_ofNat, Complex.re_ofReal_mul]
    simp only [mul_assoc]; ring
  rw [masks_card, hat_zero, one, Complex.ofReal_re, show √4096 = 64 from sqrt_eq_iff_mul_self_eq_of_pos (by norm_num) |>.2
    (by norm_num)] at h
  simp only [chars_masks, e, ← mul_sum, ← law] at h
  rw [mul_sum, ← low_eval] at h
  have root : √(∑ b ∈ range P4, coinLaw b ^ 2) ≤ 1 := sqrt_le_one.2 (squares_le pos one)
  have t : (P4 : ℝ) = 349707832321 := by rw [tt_eq]; norm_num
  rw [← mul_sum, t]
  rw [t] at h
  generalize ∑ l : Fin (2 ^ signingPlan.maskBits), noiseChance (y - signingPlan.maskOf l - signingPlan.offset) = s at h ⊢
  generalize lowBand.eval P4 (fun _ => 1) y = z at h ⊢
  generalize √(∑ b ∈ range P4, coinLaw b ^ 2) = r at h root
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

end

open Graupel.Proof.Head.Label (tt_eq)
def dampedTerm (k : ℕ) : ℚ := size k * drop (1977 / 10 ^ 8 * k ^ 2) * ((1 + 1 / (1 + 1408 / 10 ^ 6 * k ^ 2)) / 2)
def sharpTerm (k : ℕ) : ℚ := size k * drop (803 / 10 ^ 8 * k ^ 2)
def restTerm (k : ℕ) : ℚ := size k ^ 2 * drop (3954 / 10 ^ 8 * k ^ 2) *
  (((1 - max (0 : ℚ) (1 - 1409 / 10 ^ 6 * k ^ 2 / 4) ^ 4) / 2) ^ 2 + (1312 / 10 ^ 6 * k) ^ 2)
theorem damped_sum : check dampedTerm 1770 (1 / 2 ^ 35) = true := by decide +kernel
theorem sharp_sum : check sharpTerm 1770 (3 / 2 ^ 36) = true := by decide +kernel
theorem rest_sum : check restTerm 1770 (2 * (1 - 1 / 2 ^ 35) * (3851 / 10 ^ 16) ^ 2) = true := by decide +kernel

theorem values (c : ℝ) : bounds c 1 = 2247 / 10 ^ 15 ∧ bounds c 2 = 61174670 / 10 ^ 12 ∧ bounds c 13 = 1 / 2 ^ 51 ∧
    bounds c 14 = 1 / 2 ^ 35 ∧ bounds c 16 = 3851 / 10 ^ 16 := by
  simp only [bounds, Cof]; norm_num [consts]
theorem bb_eq : (shiftCap : ℝ) = 4681 / 100000 := by norm_num [shiftCap]
theorem angle_low (k : Fin 1770) : bandAngle lowBand k = angleOf (k.val + 1) := by
  simp only [bandAngle, lowBand, angleOf, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
theorem norm_low (k : Fin 1770) : ‖lowBand.coeff k‖ = 2 * ‖valueTransform (k.val + 1)‖ := by
  simp only [lowBand, norm_mul, Complex.norm_conj, Complex.norm_ofNat]
theorem eval_low (d : Fin 1770 → ℂ) (y : ℝ) :
    lowBand.eval P4 d y = ∑ k : Fin 1770, (lowBand.coeff k * d k * cis (angleOf (k.val + 1) * y)).re := by
  refine sum_congr rfl fun k _ => ?_
  rw [cis, angleOf, show lowBand.freq k = k.val + 1 from rfl]
  generalize P4 = t
  push_cast; rfl

theorem eval_le {g : ℕ → ℚ} {B : ℚ} (hc : check g 1770 B = true) {d : Fin 1770 → ℂ}
    (h : ∀ k, ‖lowBand.coeff k‖ * ‖d k‖ ≤ g (k.val + 1)) (y : ℝ) : |lowBand.eval P4 d y| ≤ B := by
  rw [eval_low]
  refine (abs_sum_le_sum_abs _ _).trans (fin_le hc fun k => (Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, norm_mul, norm_cis, mul_one]; exact h k

def depth (k : ℕ) : ℝ := angleOf k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * shiftCap ^ 2) / 2
theorem depth_mem (k : ℕ) : 1408 / 10 ^ 6 * (k : ℝ) ^ 2 ≤ depth k ∧ depth k ≤ 1409 / 10 ^ 6 * (k : ℝ) ^ 2 := by
  have a := mul_le_mul (omega_sq k).1 fit_sq.1 (by norm_num) (sq_nonneg _)
  have b := mul_le_mul (omega_sq k).2 fit_sq.2 (sq_nonneg _) (sq_nonneg _)
  have c := sq_nonneg (k : ℝ)
  rw [depth, bb_eq]
  rw [mul_pow, mul_pow] at a b
  constructor <;> linarith
theorem damping_eq (k : Fin 1770) : bandDamping k = ((1 + exp (-depth (k.val + 1))) / 2 : ℝ) := by
  rw [bandDamping, angle_low, depth]
theorem damping_le (k : Fin 1770) : ‖bandDamping k‖ ≤ (1 + 1 / (1 + 1408 / 10 ^ 6 * ((k.val + 1 : ℕ) : ℝ) ^ 2)) / 2 := by
  rw [damping_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), exp_neg, one_div]
  have := inv_anti₀ (by positivity) ((add_le_add_right (depth_mem (k.val + 1)).1 1).trans
    ((add_comm _ _).trans_le (add_one_le_exp _)))
  linarith

theorem dec_le (k : Fin 1770) {c v : ℝ} (h : v ≤ (1 - rho ^ 2) * natScale ^ 2 * (1 + bounds c 1) ^ 2 * shiftCap ^ 2 / rho ^ 2) :
    ‖dec P4 (lowBand.freq k) v‖ ≤ exp (1174 / 10 ^ 8 * ((k.val + 1 : ℕ) : ℝ) ^ 2) := by
  rw [dec, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, ← bandAngle, angle_low]
  rw [rho_sq, (values c).1, bb_eq] at h
  have a := mul_le_mul_of_nonneg_left h (sq_nonneg (angleOf (k.val + 1)))
  have b := (omega_sq (k.val + 1)).2
  have c := sq_nonneg ((k.val + 1 : ℕ) : ℝ)
  rw [mul_pow, mul_pow] at b
  linarith

theorem gap_le (k : Fin 1770) {c b2 r : ℝ} (h0 : 0 ≤ b2) (h1 : b2 ≤ shiftCap ^ 2) (h2 : |r| ≤ bounds c 2) :
    ‖Complex.exp (-(Complex.I * (bandAngle lowBand k * (natScale * (-(b2 / 2) - r)) : ℝ))) *
      Real.exp (-(bandAngle lowBand k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * b2) / 2)) - bandDamping k‖ ^ 2 ≤
    ((1 - max 0 (1 - 1409 / 10 ^ 6 * ((k.val + 1 : ℕ) : ℝ) ^ 2 / 4) ^ 4) / 2) ^ 2 + (1312 / 10 ^ 6 * (k.val + 1 : ℕ)) ^ 2 := by
  rw [damping_eq, angle_low]
  have hd : 0 ≤ depth (k.val + 1) := le_trans (by positivity) (depth_mem _).1
  refine (gap_sq (exp_pos _).le (exp_le_exp.2 (neg_le_neg ?_)) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans
    (add_le_add (pow_le_pow_left₀ ?_ ?_ 2) ?_)
  · rw [depth]; gcongr
  · linarith [exp_le_one_iff.2 (neg_nonpos.2 hd)]
  · linarith [pow_le_exp (depth_mem (k.val + 1)).2]
  · rw [(values c).2.1] at h2
    rw [bb_eq] at h1
    have a : |-(b2 / 2) - r| ≤ 11568 / 10 ^ 7 := abs_le.2 ⟨by linarith [(abs_le.1 h2).2], by linarith [(abs_le.1 h2).1]⟩
    have b := mul_le_mul (omega_mem (k.val + 1)).2 a (abs_nonneg _) (by positivity)
    rw [← sq_abs, ← mul_assoc, abs_mul, abs_of_nonneg (omega_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg (omega_nonneg _) (abs_nonneg _))
      (by linarith [Nat.cast_nonneg (α := ℝ) (k.val + 1)]) 2

theorem low_le (k : Fin 1770) :
    ‖lowBand.coeff k‖ ≤ size (k.val + 1) * exp (-(1977 / 10 ^ 8 * ((k.val + 1 : ℕ) : ℝ) ^ 2)) := by
  have h := label_le fall coin mask_ok k.val.succ_pos k.2
  rw [norm_low, valueTransform, norm_mul, norm_cis]
  rwa [Rejection.valueTransform, norm_mul, norm_cis] at h

theorem damped (y : ℝ) : |lowBand.eval P4 bandDamping y| ≤ 1 / 2 ^ 35 := by
  refine (eval_le damped_sum (fun k => ?_) y).trans_eq (by norm_num)
  have a := low_le k
  have b := damping_le k
  have s : (0 : ℝ) ≤ size (k.val + 1) := size_nonneg fall coin mask_ok k.val.succ_pos k.2
  generalize k.val + 1 = n at *
  have c : exp (-(1977 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ drop (1977 / 10 ^ 8 * n ^ 2) :=
    exp_le_drop (by positivity) (by push_cast; exact le_rfl)
  rw [dampedTerm]
  push_cast
  exact mul_le_mul (a.trans (mul_le_mul_of_nonneg_left c s)) b (norm_nonneg _) (mul_nonneg s ((exp_pos _).le.trans c))

theorem sharp {c v : ℝ} (h : v ≤ (1 - rho ^ 2) * natScale ^ 2 * (1 + bounds c 1) ^ 2 * shiftCap ^ 2 / rho ^ 2) (y : ℝ) :
    |lowBand.eval P4 (fun k => dec P4 (lowBand.freq k) v) y| ≤ 3 / 2 ^ 36 := by
  refine (eval_le sharp_sum (fun k => ?_) y).trans_eq (by norm_num)
  have a := low_le k
  have b := dec_le k h
  have s : (0 : ℝ) ≤ size (k.val + 1) := size_nonneg fall coin mask_ok k.val.succ_pos k.2
  generalize k.val + 1 = n at *
  have c : exp (-(1977 / 10 ^ 8 * (n : ℝ) ^ 2 - 1174 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ drop (803 / 10 ^ 8 * n ^ 2) :=
    exp_le_drop (by positivity) (by push_cast; linarith)
  rw [sharpTerm, Rat.cast_mul]
  refine (mul_le_mul a b (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc, ← exp_add, neg_add_eq_sub, ← neg_sub]
  exact mul_le_mul_of_nonneg_left c s

theorem squares {c b2 r : ℝ} (h0 : 0 ≤ b2) (h1 : b2 ≤ shiftCap ^ 2) (h2 : |r| ≤ bounds c 2) :
    ∑ k : Fin 1770, ‖lowBand.coeff k * (Complex.exp (-(Complex.I * (bandAngle lowBand k * (natScale * (-(b2 / 2) - r)) : ℝ))) *
      Real.exp (-(bandAngle lowBand k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * b2) / 2)) - bandDamping k)‖ ^ 2 ≤
    2 * (1 - 1 / 2 ^ 35) * (3851 / 10 ^ 16) ^ 2 := by
  refine (fin_le rest_sum fun k => ?_).trans_eq (by norm_num)
  have a := pow_le_pow_left₀ (norm_nonneg _) (low_le k) 2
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

theorem eval_sub (A d : Fin 1770 → ℂ) (y : ℝ) : lowBand.eval P4 A y - lowBand.eval P4 d y =
    ∑ k : Fin 1770, (lowBand.coeff k * (A k - d k) * cis (angleOf (k.val + 1) * y)).re := by
  rw [eval_low, eval_low, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [← Complex.sub_re, mul_sub, sub_mul]

theorem share (l : Fin P4) : bandDensity signingPlan lowBand bandDamping l = (1 + lowBand.eval P4 bandDamping l.val) / P4 := rfl

theorem rest_le (A : Fin 1770 → ℂ) {e : ℝ} (he : e < 1) (h : ∀ y, |lowBand.eval P4 bandDamping y| ≤ e) :
    ∑ l : Fin P4, bandDensity signingPlan lowBand bandDamping l * ((lowBand.eval P4 A l.val - lowBand.eval P4 bandDamping l.val) /
      (1 + lowBand.eval P4 bandDamping l.val)) ^ 2 ≤ 1 / (P4 * (1 - e)) * (P4 / 2 * ∑ k, ‖lowBand.coeff k * (A k - bandDamping k)‖ ^ 2) := by
  have ht : (0 : ℝ) < P4 := by rw [tt_eq]; norm_num
  rw [← meanSquare, mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [share, ← eval_sub]
  exact weigh ht he (h _)

theorem labels : Labels noiseChance lowBand bandDamping scale where
  band y := (values scale).2.2.1 ▸ band y
  apart k h := by
    have a : (P4 : ℤ) ≤ k.val + 1 := Int.le_of_dvd (by omega) h
    have b : (P4 : ℤ) = 349707832321 := by norm_num
    have := k.2
    omega
  damped l := (values scale).2.2.2.1 ▸ damped l.val
  sharp v _ h y := sharp h y
  rest b2 r h0 h1 h2 := by
    refine (rest_le _ (by norm_num) (damped)).trans ?_
    rw [(values scale).2.2.2.2]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (squares h0 h1 h2) (by positivity))
      (by rw [tt_eq]; norm_num)).trans_eq ?_
    rw [tt_eq]; norm_num
end Graupel.Lopsided.Label
