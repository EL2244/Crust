import Graupel.Proof.HeadLabelSize
open Common Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Label
open Finset Real Mldsa.LawG.VG
open Graupel.Proof.Gate (bounds)
open Graupel.Rejection.Abstract (rho)

theorem values (c : ℝ) : bounds c 1 = 2247 / 10 ^ 15 ∧ bounds c 2 = 61174670 / 10 ^ 12 ∧ bounds c 13 = 1 / 2 ^ 51 ∧
    bounds c 14 = 1 / 2 ^ 35 ∧ bounds c 16 = 45 / 10 ^ 14 := by
  simp only [bounds, Cof]; norm_num [Gate.consts]
theorem fit_sq : 99999 / 100000 ≤ (1 + tiltFit) ^ 2 ∧ (1 + tiltFit) ^ 2 ≤ 100001 / 100000 := by
  rw [tiltFit, tt_eq]; norm_num [natScale, natUnits, q]
theorem bb_eq : (shiftCap : ℝ) = 6115 / 100000 := by norm_num [shiftCap]
theorem rho_sq : rho ^ 2 = 120 / 121 := sq_sqrt (by norm_num)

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

theorem fin_le {g : ℕ → ℚ} {n : ℕ} {B : ℚ} (hc : check g n B = true) {f : Fin n → ℝ} (h : ∀ k, f k ≤ g (k.val + 1)) :
    ∑ k, f k ≤ B := by
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => (g (k + 1) : ℝ))]
  exact sum_le hc (f := fun k => g k) fun _ _ _ => le_rfl
theorem eval_le {g : ℕ → ℚ} {B : ℚ} (hc : check g 1770 B = true) {d : Fin 1770 → ℂ}
    (h : ∀ k, ‖lowBand.coeff k‖ * ‖d k‖ ≤ g (k.val + 1)) (y : ℝ) : |lowBand.eval P4 d y| ≤ B := by
  rw [eval_low]
  refine (abs_sum_le_sum_abs _ _).trans (fin_le hc fun k => (Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, norm_mul, norm_cis, mul_one]; exact h k

def depth (k : ℕ) : ℝ := angleOf k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * shiftCap ^ 2) / 2
theorem depth_mem (k : ℕ) : 2403 / 10 ^ 6 * (k : ℝ) ^ 2 ≤ depth k ∧ depth k ≤ 2404 / 10 ^ 6 * (k : ℝ) ^ 2 := by
  have a := mul_le_mul (omega_sq k).1 fit_sq.1 (by norm_num) (sq_nonneg _)
  have b := mul_le_mul (omega_sq k).2 fit_sq.2 (sq_nonneg _) (sq_nonneg _)
  have c := sq_nonneg (k : ℝ)
  rw [depth, bb_eq]
  rw [mul_pow, mul_pow] at a b
  constructor <;> linarith
theorem damping_eq (k : Fin 1770) : bandDamping k = ((1 + exp (-depth (k.val + 1))) / 2 : ℝ) := by
  rw [bandDamping, angle_low, depth]
theorem damping_le (k : Fin 1770) : ‖bandDamping k‖ ≤ (1 + 1 / (1 + 2403 / 10 ^ 6 * ((k.val + 1 : ℕ) : ℝ) ^ 2)) / 2 := by
  rw [damping_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), exp_neg, one_div]
  have := inv_anti₀ (by positivity) ((add_le_add_right (depth_mem (k.val + 1)).1 1).trans
    ((add_comm _ _).trans_le (add_one_le_exp _)))
  linarith

theorem dec_le (k : Fin 1770) {c v : ℝ} (h : v ≤ (1 - rho ^ 2) * natScale ^ 2 * (1 + bounds c 1) ^ 2 * shiftCap ^ 2 / rho ^ 2) :
    ‖dec P4 (lowBand.freq k) v‖ ≤ exp (2003 / 10 ^ 8 * ((k.val + 1 : ℕ) : ℝ) ^ 2) := by
  rw [dec, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, ← bandAngle, angle_low]
  rw [rho_sq, (values c).1, bb_eq] at h
  have a := mul_le_mul_of_nonneg_left h (sq_nonneg (angleOf (k.val + 1)))
  have b := (omega_sq (k.val + 1)).2
  have c := sq_nonneg ((k.val + 1 : ℕ) : ℝ)
  rw [mul_pow, mul_pow] at b
  linarith

theorem gap_sq {r f lo : ℝ} (h0 : 0 ≤ lo) (h1 : lo ≤ r) (h2 : r ≤ 1) :
    ‖Complex.exp (-(Complex.I * f)) * r - ((1 + lo) / 2 : ℝ)‖ ^ 2 ≤ ((1 - lo) / 2) ^ 2 + f ^ 2 := by
  have e : ‖Complex.exp (-(Complex.I * f)) * r - ((1 + lo) / 2 : ℝ)‖ ^ 2 =
      (r - (1 + lo) / 2) ^ 2 + 2 * (r * ((1 + lo) / 2) * (1 - cos f)) := by
    generalize (1 + lo) / 2 = d
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_re, Complex.exp_im]
    linear_combination r ^ 2 * sin_sq_add_cos_sq f
  have a : (r - (1 + lo) / 2) ^ 2 ≤ ((1 - lo) / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have b : r * ((1 + lo) / 2) ≤ 1 := mul_le_one₀ h2 (by linarith) (by linarith)
  have c := mul_le_of_le_one_left (sub_nonneg.2 (cos_le_one f)) b
  linarith [one_sub_sq_div_two_le_cos (x := f)]

theorem pow_le_exp {y z : ℝ} (h : y ≤ z) : max 0 (1 - z / 4) ^ 4 ≤ exp (-y) := by
  rcases le_total z 4 with h4 | h4
  · rw [max_eq_right (by linarith)]
    exact (one_sub_div_pow_le_exp_neg (n := 4) (by exact_mod_cast h4)).trans (exp_le_exp.2 (by linarith))
  · rw [max_eq_left (by linarith), zero_pow (by norm_num)]; exact (exp_pos _).le

theorem gap_le (k : Fin 1770) {c b2 r : ℝ} (h0 : 0 ≤ b2) (h1 : b2 ≤ shiftCap ^ 2) (h2 : |r| ≤ bounds c 2) :
    ‖Complex.exp (-(Complex.I * (bandAngle lowBand k * (natScale * (-(b2 / 2) - r)) : ℝ))) *
      Real.exp (-(bandAngle lowBand k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * b2) / 2)) - bandDamping k‖ ^ 2 ≤
    ((1 - max 0 (1 - 2404 / 10 ^ 6 * ((k.val + 1 : ℕ) : ℝ) ^ 2 / 4) ^ 4) / 2) ^ 2 + (2190 / 10 ^ 6 * (k.val + 1 : ℕ)) ^ 2 := by
  rw [damping_eq, angle_low]
  have hd : 0 ≤ depth (k.val + 1) := le_trans (by positivity) (depth_mem _).1
  refine (gap_sq (exp_pos _).le (exp_le_exp.2 (neg_le_neg ?_)) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans
    (add_le_add (pow_le_pow_left₀ ?_ ?_ 2) ?_)
  · rw [depth]; gcongr
  · linarith [exp_le_one_iff.2 (neg_nonpos.2 hd)]
  · linarith [pow_le_exp (depth_mem (k.val + 1)).2]
  · rw [(values c).2.1] at h2
    rw [bb_eq] at h1
    have a : |-(b2 / 2) - r| ≤ 19309 / 10 ^ 7 := abs_le.2 ⟨by linarith [(abs_le.1 h2).2], by linarith [(abs_le.1 h2).1]⟩
    have b := mul_le_mul (omega_mem (k.val + 1)).2 a (abs_nonneg _) (by positivity)
    rw [← sq_abs, ← mul_assoc, abs_mul, abs_of_nonneg (omega_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg (omega_nonneg _) (abs_nonneg _))
      (by linarith [Nat.cast_nonneg (α := ℝ) (k.val + 1)]) 2
end Graupel.Proof.Head.Label
