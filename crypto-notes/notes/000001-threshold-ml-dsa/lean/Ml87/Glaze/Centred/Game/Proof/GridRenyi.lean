import Ml87.Glaze.Centred.Game.Proof.GridRatio
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Common.Tools.Renyi
-- A copy of `Ml87.Glaze.Game.Proof.GridRenyi` for lists of rows, files and three widths.
/-! # The Rényi divergence of one coefficient -/
noncomputable section
namespace Glaze.Game.Grid
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (rho_sqrt tsum_rho join)
open Finset (univ range)
open scoped ENNReal
variable {ι : Type} [Fintype ι] (p : ℝ) (V : ι → ℝ) (v g : ℝ)
variable {p V v g}

theorem exp_le_square (h : ℝ) : exp h - 1 - h ≤ 0.535 * (exp (h ^ 2) - 1) := by
  have q := quadratic_le_exp_of_nonneg (sq_nonneg h)
  rcases le_total h (-1) with lo | lo
  · nlinarith [exp_le_exp.2 lo, exp_neg_one_lt_d9, sq_nonneg (h ^ 2), sq_nonneg (h + 1)]
  rcases le_total h 1 with hi | one
  · have := (abs_le.1 (exp_bound (abs_le.2 ⟨lo, hi⟩) (n := 4) four_pos)).2
    rw [Even.pow_abs (by decide)] at this
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg (h - 200 / 517)), sq_nonneg h]
  rcases le_total h 2 with hi | two
  · obtain ⟨t, rfl⟩ : ∃ t, h = 1 + t := ⟨h - 1, by ring⟩
    have t0 : 0 ≤ t := by linarith
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := t) (abs_le.2 ⟨by linarith, by linarith⟩))).2
    have e : exp 1 * exp t ≤ 2.72 * (1 + t + t ^ 2) :=
      mul_le_mul (exp_one_lt_d9.le.trans (by norm_num)) (by linarith) (exp_pos _).le (by norm_num)
    rw [exp_add]
    nlinarith [mul_nonneg t0 (sq_nonneg (t - 0.3)), sq_nonneg (t ^ 2)]
  · have e : exp h * 3 ≤ exp (h ^ 2) := by
      rw [show h ^ 2 = h + (h ^ 2 - h) by ring, exp_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [add_one_le_exp (h ^ 2 - h)]) (exp_pos _).le
    linarith [exp_pos h]
theorem power_le {Y x : ℝ} (h : |Y - 1| ≤ 0.00073) (hx : (16396 * (Y - 1)) ^ 2 ≤ x) :
    Y ^ (1 - 2 ^ 14 : ℝ) + 16383 * Y + 0.5351 ≤ 16384 + 0.5351 * exp x := by
  obtain ⟨lo, hi⟩ := abs_le.1 h
  have Y0 : 0 < Y := by linarith
  have up := log_le_sub_one_of_pos Y0
  have down : Y - 1 - 1.00074 * (Y - 1) ^ 2 ≤ log Y := le_trans (by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ Y0]
    nlinarith [mul_nonneg (sq_nonneg (Y - 1)) (show 0 ≤ 1.00074 * Y - 1 by linarith)]) (one_sub_inv_le_log_of_pos Y0)
  have small : (Y - 1) ^ 2 ≤ 0.00073 * |Y - 1| := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have near : (log Y * (1 - 2 ^ 14)) ^ 2 ≤ (16396 * |Y - 1|) ^ 2 := sq_le_sq' (by linarith [le_abs_self (Y - 1), abs_nonneg (Y - 1)])
    (by linarith [neg_abs_le (Y - 1), abs_nonneg (Y - 1)])
  rw [mul_pow 16396, sq_abs, ← mul_pow] at near
  have q := exp_le_square (log Y * (1 - 2 ^ 14))
  have m := exp_le_exp.2 (near.trans hx)
  have u := sq_nonneg (Y - 1)
  rw [rpow_def_of_pos Y0]
  rw [mul_pow] at hx
  generalize exp (log Y * (1 - 2 ^ 14)) = a, exp ((log Y * (1 - 2 ^ 14)) ^ 2) = b, (Y - 1) ^ 2 = w at q m u hx down ⊢
  linarith [add_one_le_exp x]
/-- The mean of `exp (l (s - c)²)` under the piece given the estimates. -/
theorem mean_square {v l G d : ℝ} (hv : 0 < v) (hl : 0 ≤ l) (hG : 0 ≤ G) (h : 1 ≤ G ^ 2 * (1 - 2 * l * v)) (hd : delta √v ≤ d) (d1 : d < 1) (c : ℝ) :
    mean (gauss √v c) (fun s => .ofReal (exp (l * (s - c) ^ 2))) ≤ .ofReal (G * ((1 + d) / (1 - d))) := by
  have w : 0 < 1 - 2 * l * v := pos_of_mul_pos_left (one_pos.trans_le (h.trans_eq (mul_comm ..))) (sq_nonneg G)
  have s := sqrt_pos.2 hv
  have v' : v ≤ v / (1 - 2 * l * v) := le_div_self hv.le w (by nlinarith)
  have hi := (theta_mem s (sqrt_le_sqrt v') c).2
  have lo := (theta_mem s le_rfl c).1
  have root : √(v / (1 - 2 * l * v)) ≤ G * √v := sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, sq_sqrt hv.le, div_le_iff₀ w]; nlinarith⟩
  have d0 := delta_nonneg √v
  have d2 := sub_pos.2 d1
  rw [mean_exp_eq s.ne' (sqrt_pos.2 (hv.trans_le v')).ne' c c 0 _ fun x => by
    rw [sq_sqrt hv.le, sq_sqrt (hv.le.trans v')]; field_simp; ring, exp_zero, one_mul]
  refine ENNReal.ofReal_le_ofReal ((div_le_div₀ (c := G * √v * √(2 * π) * (1 + d)) (d := √v * √(2 * π) * (1 - d)) (by
    have := d0.trans hd; positivity) (hi.trans (by gcongr)) (by positivity) (le_trans (by gcongr) lo)).trans_eq (by field_simp))
theorem delta_le (h : Facts p V v g) : delta √v ≤ 2 * fall v 1 + 1 / 10 ^ 9 := by
  have hv : 0 < v := by linarith [h.post.1]
  have big : 34 ≤ 2 * π ^ 2 * v * 2 ^ 2 := by nlinarith [pi_sq_gt, h.post.1]
  have near := (abs_le.1 (theta_near hv 1 (by push_cast; nlinarith) 0)).2
  have small : fall v 2 ≤ 1 / 10 ^ 10 := by
    rw [fall, exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num [Nat.factorial]) ((pow_div_factorial_le_exp 34 (by norm_num) 20).trans
      (exp_le_exp.2 big)))
  rw [theta_zero_eq (sqrt_pos.2 hv), mul_div_cancel_left₀ _ (by positivity)] at near
  norm_num at near small ⊢
  linarith
theorem shares_le {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (h : a + b + e ≤ 1) (x y w : ℝ) :
    (x + y + w) ^ 2 ≤ x ^ 2 / a + y ^ 2 / b + w ^ 2 / e := by
  have := Finset.sq_sum_div_le_sum_sq_div univ ![x, y, w] (g := ![a, b, e]) fun i _ => by fin_cases i <;> assumption
  simp only [Fin.sum_univ_three, Matrix.cons_val] at this
  exact (le_div_self (sq_nonneg _) (by positivity) h).trans this
/-- The divergence of order `2¹⁴`, from a bound on the ratio with three terms, which get the shares `a`, `b` and `e` of a square. -/
theorem renyi_one (h : Facts p V v g) (hε : ∑ k ∈ range 32, height p V v g (k + 1) ≤ 1 / 1000) (two : spin p V v 2 ≤ 1 / 1000)
    {A B E a b e G d : ℝ} (near : ∀ (c : ℝ) (s : ℤ), |ratio p V v g c s - 1| ≤ A * |cos (2 * π * c)| + B * |s - c| + E ∧
      |ratio p V v g c s - 1| ≤ 0.00073) (shares : 0 < a ∧ 0 < b ∧ 0 < e ∧ a + b + e ≤ 1) (hG : 0 ≤ G)
    (wide : 1 ≤ G ^ 2 * (1 - 2 * ((16396 * B) ^ 2 / b) * v)) (hd : delta √v ≤ d) (d1 : d < 1) :
    renyi (2 ^ 14) (joint p V) (mapped p V v g) ≤ .ofReal (1 + 0.5351 * (exp ((16396 * E) ^ 2 / e) *
      (1 + 0.5005 * (exp ((16396 * A) ^ 2 / a) - 1)) * (G * ((1 + d) / (1 - d))) - 1)) := by
  obtain ⟨ha, hb, he, sum⟩ := shares
  have hv : 0 < v := by linarith [h.post.1]
  have square (c : ℝ) (s : ℤ) : (16396 * (ratio p V v g c s - 1)) ^ 2 ≤
      (16396 * E) ^ 2 / e + (16396 * A) ^ 2 / a * cos (2 * π * c) ^ 2 + (16396 * B) ^ 2 / b * (s - c) ^ 2 := by
    have := abs_le.1 (near c s).1
    refine (sq_le_sq' (by linarith) (by linarith)).trans ((shares_le ha hb he sum (16396 * A * |cos (2 * π * c)|) (16396 * B * |s - c|)
      (16396 * E)).trans_eq ?_)
    simp only [mul_pow, sq_abs]; ring
  have l0 : 0 ≤ (16396 * B) ^ 2 / b := by positivity
  have w0 : 0 ≤ exp ((16396 * A) ^ 2 / a) - 1 := sub_nonneg.2 (one_le_exp (by positivity))
  have G0 : 0 ≤ G * ((1 + d) / (1 - d)) := by have := (delta_nonneg _).trans hd; have := sub_pos.2 d1; positivity
  have tilt := mean_square hv l0 hG wide hd d1
  generalize (16396 * E) ^ 2 / e = x₀, (16396 * A) ^ 2 / a = x₁, (16396 * B) ^ 2 / b = x₂, G * ((1 + d) / (1 - d)) = H at *
  have pos (c : ℝ) (s : ℤ) : 0 < ratio p V v g c s := by linarith [(abs_le.1 (near c s).2).1]
  have e₁ : renyi (2 ^ 14) (joint p V) (mapped p V v g) =
      mean (joint p V) fun x => .ofReal (ratio p V v g (centre V v x.1) x.2 ^ (1 - 2 ^ 14 : ℝ)) := by
    rw [renyi_eq_sum]
    refine tsum_congr fun ⟨y, s⟩ => ?_
    rw [mapped_eq h hε, ENNReal.mul_rpow_of_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ← mul_assoc,
      split_rpow (PMF.apply_ne_top _ _) (by norm_num), ENNReal.ofReal_rpow_of_pos (pos ..)]
  have e₂ : mean (joint p V) (fun x => .ofReal (ratio p V v g (centre V v x.1) x.2)) = 1 :=
    (tsum_congr fun ⟨y, s⟩ => (mapped_eq h hε y s).symm).trans (PMF.tsum_coe _)
  have e₃ : joint p V = (seen p V).bind fun y => (gauss √v (centre V v y)).map (y, ·) :=
    PMF.ext fun ⟨y, s⟩ => (posterior h y s).trans (pair_apply (seen p V) (fun y => gauss √v (centre V v y)) y s).symm
  have chord (c : ℝ) : exp (x₁ * cos (2 * π * c) ^ 2) ≤ 1 + (exp x₁ - 1) / 2 * (1 + cos (2 * π * (2 * c + 0))) := by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ x₁) (sub_nonneg.2 (cos_sq_le_one (2 * π * c))) (sq_nonneg (cos (2 * π * c)))
      (sub_add_cancel ..)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_comm _ x₁] at this
    rw [show 2 * π * (2 * c + 0) = 2 * (2 * π * c) by ring, cos_two_mul]
    linarith
  have E : mean (joint p V) (fun x => .ofReal (exp (x₀ + x₁ * cos (2 * π * centre V v x.1) ^ 2 + x₂ * (x.2 - centre V v x.1) ^ 2))) ≤
      .ofReal (exp x₀ * (1 + 0.5005 * (exp x₁ - 1)) * H) := by
    have wave (c : ℝ) : 0 ≤ 1 + cos c := by linarith [neg_one_le_cos c]
    simp only [e₃, mean_bind, mean_map, exp_add, ENNReal.ofReal_mul' (exp_pos _).le, mean_mul]
    calc _ ≤ mean (seen p V) fun y => .ofReal (exp x₀) * (1 + .ofReal ((exp x₁ - 1) / 2) *
            .ofReal (1 + cos (2 * π * (2 * centre V v y + 0)))) * .ofReal H := mean_mono _ fun y _ => by
          gcongr
          · rw [← ENNReal.ofReal_mul' (wave _), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by linarith) (wave _))]
            exact ENNReal.ofReal_le_ofReal (chord _)
          · exact tilt _
      _ ≤ _ := by
          rw [mean_mul_const, mean_mul, mean_add, mean_const, mean_mul, seen_wave h, mul_zero, cos_zero, mul_one,
            ENNReal.ofReal_mul' G0, ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (div_nonneg w0 two_pos.le),
            ENNReal.ofReal_add zero_le_one (mul_nonneg (by norm_num) w0), ENNReal.ofReal_one]
          exact mul_le_mul_left (mul_le_mul_right (add_le_add_right (ENNReal.ofReal_le_ofReal (by nlinarith)) _) _) _
  have all := mean_mono (joint p V) (g := fun x => .ofReal (ratio p V v g (centre V v x.1) x.2 ^ (1 - 2 ^ 14 : ℝ)) +
      .ofReal 16383 * .ofReal (ratio p V v g (centre V v x.1) x.2) + .ofReal 0.5351) (g' := fun x => .ofReal 0.5351 *
      .ofReal (exp (x₀ + x₁ * cos (2 * π * centre V v x.1) ^ 2 + x₂ * (x.2 - centre V v x.1) ^ 2)) + .ofReal 16384) fun x _ => by
    have := pos (centre V v x.1) x.2
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((power_le (near ..).2 (square ..)).trans_eq (add_comm ..))
  rw [mean_add_const, mean_add_const, mean_add, mean_mul, mean_mul, ← e₁, e₂, mul_one, add_assoc,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at all
  have K0 : 0 ≤ exp x₀ * (1 + 0.5005 * (exp x₁ - 1)) * H := by positivity
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (all.trans ((add_le_add_left (mul_le_mul_right E _) _).trans ?_))
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Glaze.Game.Grid
