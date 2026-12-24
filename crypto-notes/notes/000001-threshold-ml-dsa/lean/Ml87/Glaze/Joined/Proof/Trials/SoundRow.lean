import Ml87.Glaze.Joined.Proof.Trials.SoundCount
import Ml87.Glaze.Joined.Proof.Trials.Table
-- A copy of `Glaze.Joined.Proof.Trials.SoundRow` at the constants of ML-DSA-87.
/-! # One row of the test, and all rows -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Real
open Finset hiding image
open scoped ENNReal
variable {x : Fin 257 → Score}

theorem exp_neg_le (n : ℕ) {a : ℝ} (h : n ≤ a) : exp (-a) ≤ 0.368 ^ n :=
  (exp_le_exp.2 (neg_le_neg h)).trans (by rw [← mul_neg_one, exp_nat_mul]; gcongr; linarith [exp_neg_one_lt_d9])
theorem root_le : √(2 * π) ≤ 2.5067 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d6]⟩
theorem theta_shift (s : ℝ) {a b : ℤ} (h : (a : Score) = b) : theta s (a / prime) = theta s (b / prime) := by
  obtain ⟨i, hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 h
  rw [← theta_add_int s _ i, show b = a + prime * i by linarith]
  congr 1; rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div, mul_div_cancel_left₀ _ (by norm_num [prime])]
/-- A residue as a fraction of the modulus, and the periodic Gaussian of width `w` on a row `v`. -/
def frac (a : Score) : ℝ := a.valMinAbs / prime
def comb (x : Fin 257 → Score) (w u : ℝ) (v : Fin 257 → ℤ) : ℝ≥0∞ := .ofReal (theta (w / prime) (∑ t, frac (x t) * v t + u))

/-- The damping of the `k`-th wave over a row. -/
theorem damping (k : ℤ) : ENNReal.ofReal (∏ t, chi (64 * π)⁻¹ (k * frac (x t))) ≤
    (near x).indicator (weight x (prime / (64 * π))) k + .ofReal 7e-6 := by
  have s : 0 < (64 * π)⁻¹ := by positivity
  have π2 := pi_sq_gt
  have δ : rho (2 * (64 * π)⁻¹) (1 / 2) * (1 + 2 * (64 * π)⁻¹ * √(2 * π)) ≤ 1e-9 := by
    have a : rho (2 * (64 * π)⁻¹) (1 / 2) ≤ 0.368 ^ 30 := by
      rw [rho, neg_div]; exact exp_neg_le 30 (by rw [le_div_iff₀ (by positivity)]; field_simp; push_cast; linarith)
    have b : (64 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
    calc _ ≤ 0.368 ^ 30 * (1 + 2 * 1 * 2.5067 : ℝ) := by gcongr; exact root_le
      _ ≤ _ := by norm_num
  have one (t) : chi (64 * π)⁻¹ (k * frac (x t)) ≤ rho (64 * π)⁻¹ (res x k t / prime) + 1e-9 := by
    have := theta_shift (64 * π)⁻¹ (a := k * (x t).valMinAbs) (b := res x k t) (by push_cast [cast_res]; rfl)
    rw [chi, frac, ← mul_div_assoc, ← Int.cast_mul, this]
    refine (chi_le s ?_).trans (add_le_add_right δ _)
    have := (k * x t).valMinAbs_mem_Ioc
    rw [abs_div, abs_of_pos (show (0 : ℝ) < prime by norm_num [prime]), div_le_div_iff₀ (by norm_num [prime]) two_pos, one_mul, ← Int.cast_abs]
    have a := (Int.cast_le (R := ℝ)).2 (show |res x k t| * 2 ≤ prime by rw [res]; grind)
    rwa [Int.cast_mul, Int.cast_natCast] at a
  have all := prod_le_add univ (fun t => chi_nonneg s _) (fun t => chi_le_one s _) (fun t => (rho_pos ..).le) (fun t => rho_le_one ..) (by norm_num) one
  have e : ∏ t, rho (64 * π)⁻¹ (res x k t / prime) = exp (-(len x k : ℝ) / (2 * (prime / (64 * π)) ^ 2)) := by
    simp only [rho, ← exp_sum, len, Int.cast_sum, ← sum_neg_distrib, sum_div]
    refine congrArg _ (sum_congr rfl fun t _ => ?_)
    push_cast; field_simp
  rw [e, card_univ, Fintype.card_fin] at all
  by_cases h : k ∈ near x
  · rw [Set.indicator_of_mem h, weight, ← ENNReal.ofReal_add (exp_pos _).le (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (all.trans (add_le_add_right (by norm_num) _))
  · have l : (410000000000 : ℝ) ^ 2 ≤ len x k := by exact_mod_cast (not_le.1 h).le
    have := exp_neg_le 12 (a := len x k / (2 * (prime / (64 * π)) ^ 2)) (by
      rw [le_div_iff₀ (by positivity), div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_pow]
      norm_num [prime] at l ⊢; nlinarith)
    rw [Set.indicator_of_notMem h, zero_add]
    rw [neg_div] at all
    exact ENNReal.ofReal_le_ofReal (all.trans ((add_le_add_left this _).trans (by norm_num)))

/-- One row, for the periodic Gaussian of width `w` and `c = w √(2π) / P`. -/
theorem row_le {w S c : ℝ} {D : ℕ} (hw : 0 < w) (hS : 0 ≤ S) (hD : 0 < D) (hc : w / prime * √(2 * π) ≤ c) (h : Spaced x (prime / (64 * π)) S D) (u : ℝ) :
    mean (each 257 fun _ => gauss 32) (comb x w u) ≤
      .ofReal (S * (c + (1 + c) / D) + 7e-6 * (1 + c)) := by
  have w0 : 0 < w / prime := div_pos hw (by norm_num [prime])
  have hg : 2 * π * (2 * π * (w / prime))⁻¹ * (w / prime) = 1 := by rw [mul_right_comm]; exact mul_inv_cancel₀ (by positivity)
  generalize (2 * π * (w / prime))⁻¹ = g at hg
  have g0 : g ≠ 0 := fun e => by simp [e] at hg
  have c0 : 0 ≤ c := le_trans (by positivity) hc
  have T : ENNReal.ofReal (w / prime * √(2 * π)) * ∑' k : ℤ, ENNReal.ofReal (rho g (k - 0)) ≤ .ofReal (1 + c) := by
    have := wave w0 hg 0 0
    simp only [mul_zero, zero_mul, add_zero, cos_zero, mul_one] at this
    rw [show ∑' k : ℤ, ENNReal.ofReal (rho g (k - 0)) = _ from tsum_weights g0 0, ← ENNReal.ofReal_mul (by positivity), theta, this]
    exact ENNReal.ofReal_le_ofReal ((theta_le_add w0 0).trans (by linarith))
  have a := h (fun k => .ofReal (rho g (k - 0))) (fun k => ENNReal.ofReal_le_one.2 (rho_le_one ..)) fun k k' l =>
    ENNReal.ofReal_le_ofReal (rho_anti _ (by rw [sub_zero, sub_zero]; exact_mod_cast sq_le_sq.2 l))
  rw [tsum_subtype (near x) fun k => ENNReal.ofReal (rho g (k - 0)) * weight x _ k] at a
  simp only [Set.indicator_mul_right _ fun k : ℤ => ENNReal.ofReal (rho g (k - 0))] at a
  refine (mean_theta_le (s' := (64 * π)⁻¹) (by positivity) (by field_simp; norm_num) w0 hg _ u).trans ?_
  refine (mul_le_mul_right (ENNReal.tsum_le_tsum fun k => mul_le_mul_right (damping k) _) _).trans ?_
  simp only [mul_add (ENNReal.ofReal (rho ..)), ENNReal.tsum_add, ENNReal.tsum_mul_right]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hS, ENNReal.ofReal_add c0 (by positivity), ENNReal.ofReal_mul (p := 7e-6) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, mul_add, ← mul_assoc, mul_comm _ (ENNReal.ofReal 7e-6)]
  refine add_le_add ((mul_le_mul_right a _).trans ?_) (mul_le_mul_right T _)
  rw [mul_left_comm, mul_add, mul_one, ← mul_div_assoc]
  gcongr

/-- All rows. -/
theorem slips_le (y : Fin 70 → Score) {w a B : ℝ} (hw : 0 < w) (ha : 0.0022 + 5251282789294080 / (2 * w ^ 2) ≤ 70 * a) (B0 : 0 ≤ B) (hB : exp a * B ≤ 0.143)
    (h : ∀ u, mean (each 257 fun _ => gauss 32) (comb x w u) ≤ .ofReal B) :
    mean testMatrix (fun G => ind (Slips x y G)) ≤ 2 ^ (-196.4 : ℝ) := by
  have p0 : (0 : ℝ) < prime := by norm_num [prime]
  have one (G : Fin 70 → Fin 257 → ℤ) : ind (Slips x y G) ≤ .ofReal (exp (5251282789294080 / (2 * w ^ 2))) * ∏ j, comb x w (frac (y j)) (G j) := by
    by_cases s : Slips x y G
    swap; · simp [ind_neg s]
    have e (j) : rho w (y j + ∑ t, G j t * x t).valMinAbs ≤ theta (w / prime) (∑ t, frac (x t) * G j t + frac (y j)) := by
      have := theta_shift (w / prime) (a := (y j + ∑ t, G j t * x t).valMinAbs) (b := ∑ t, (x t).valMinAbs * G j t + (y j).valMinAbs)
        (by push_cast; simp only [mul_comm, add_comm])
      rw [Int.cast_add, Int.cast_sum, add_div, sum_div] at this
      simp only [Int.cast_mul] at this
      simp only [frac, div_mul_eq_mul_div, ← this]
      refine le_trans (le_of_eq ?_) (rho_le_theta (div_pos hw p0) _)
      rw [← rho_mul p0.ne', mul_div_cancel₀ _ p0.ne']
    simp only [comb]
    rw [ind_pos s, ← ENNReal.ofReal_prod_of_nonneg fun j _ => (theta_pos (div_pos hw p0) _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.one_le_ofReal]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => (rho_pos ..).le) fun j _ => e j) (exp_pos _).le)
    simp only [rho, ← exp_sum, ← exp_add, ← sum_div, ← add_div, sum_neg_distrib]
    exact one_le_exp (div_nonneg (sub_nonneg.2 (by exact_mod_cast s)) (by positivity))
  refine (matrix_le.mean_le _).trans ((mul_le_mul_right ((mean_mono (each 70 fun _ => each 257 fun _ => gauss 32) fun G _ => one G).trans
    ((mean_mul ..).trans_le (mul_le_mul_right ((mean_each_prod _ fun j => comb x w (frac (y j))).trans_le (prod_le_prod' fun j _ => h _)) _))) _).trans ?_)
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow B0, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ exp a ^ 70 * B ^ 70 := by rw [← exp_nat_mul]; gcongr; exact_mod_cast ha
    _ ≤ 0.143 ^ 70 := by rw [← mul_pow]; gcongr
    _ ≤ _ := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
      rw [← rpow_natCast (2 ^ _), ← rpow_mul two_pos.le, show (-196.4 : ℝ) * (5 : ℕ) = -(982 : ℕ) by norm_num, rpow_neg two_pos.le, rpow_natCast,
        show (2 : ℝ) ^ 982 = (2 ^ 196) ^ 5 * 4 by rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add], mul_inv, ← inv_pow]
      calc _ ≤ ((2 ^ 196 : ℝ)⁻¹ * 0.755) ^ 5 := by gcongr; norm_num
        _ ≤ _ := by rw [mul_pow]; gcongr; norm_num

end Glaze.Game.Joined.Trials
