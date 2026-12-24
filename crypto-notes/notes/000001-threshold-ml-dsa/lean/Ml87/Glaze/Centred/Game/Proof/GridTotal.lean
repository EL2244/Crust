import Ml87.Glaze.Centred.Game.Proof.GridOne
-- A copy of `Ml87.Glaze.Game.Proof.GridTotal` for lists of rows, files and three widths.
/-! # The sum of all weights of the map, as a sum of waves in the fraction -/
noncomputable section
namespace Glaze.Game.Grid
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (rho_sqrt tsum_rho join)
open Finset (univ range)
open scoped ENNReal
variable {ι : Type} [Fintype ι] (p : ℝ) (V : ι → ℝ) (v g : ℝ)

/-- The characteristic function of the centre at `2 π k`. -/
def spin (k : ℝ) : ℝ := chi p (k * (1 - v / p)) * ∏ m, chi (V m) (k * (v / V m))
/-- The height of the wave `k` in the sum of all weights. -/
def height (k : ℝ) : ℝ := 2 * fall g k * spin p V v k
/-- The sum of all weights on the scale on which it is near 1. -/
def level (r : ℤ) : ℝ := (total p V v g r).toReal / (√g * √(2 * π))
variable {p V v g}

theorem spin_nonneg (k : ℝ) : 0 ≤ spin p V v k := mul_nonneg (chi_nonneg ..) (Finset.prod_nonneg fun _ _ => chi_nonneg ..)
theorem height_nonneg (k : ℝ) : 0 ≤ height p V v g k := mul_nonneg (mul_pos two_pos (fall_pos ..)).le (spin_nonneg k)
theorem spin_le_one (h : Facts p V v g) (k : ℝ) : spin p V v k ≤ 1 :=
  mul_le_one₀ (chi_le_one (by linarith [h.prior]) _) (Finset.prod_nonneg fun _ _ => chi_nonneg ..)
    (Finset.prod_le_one₀ (fun _ _ => chi_nonneg ..) fun m _ => chi_le_one (by linarith [h.wide m]) _)
theorem exp_le_half_pow {x : ℝ} (n : ℕ) (h : n * 0.6931471808 ≤ x) : exp (-x) ≤ 2⁻¹ ^ n := by
  rw [← exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← exp_nat_mul, log_inv]
  exact exp_le_exp.2 (by nlinarith [log_two_lt_d9, n.cast_nonneg (α := ℝ)])
/-- The first wave is at least that of a normal centre, up to a small factor. -/
theorem le_spin_one (h : Facts p V v g) : fall v 1 * exp (-(1 / 10 ^ 5)) ≤ spin p V v 1 := by
  have small {W : ℝ} (hW : 1.6 ≤ W) : fall W 1 ≤ 2⁻¹ ^ 45 := exp_le_half_pow 45 (by push_cast; nlinarith [pi_sq_gt])
  have hv : 0 < v := by linarith [h.post.1]
  have hp : 0 < p := by linarith [h.prior]
  have hV (m) : 0 < V m := by linarith [h.wide m]
  refine le_trans ?_ (mul_le_mul (le_chi (by linarith [h.prior]) _ 1) (Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun m _ =>
    le_chi (by linarith [h.wide m]) _ 0) (by positivity) (chi_nonneg ..))
  rw [fall, ← exp_add, ← exp_sum, ← exp_add, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine exp_le_exp.2 ?_
  have e : ∑ m, -(2 * π ^ 2 * V m * (1 * (v / V m) - (0 : ℤ)) ^ 2) = -(2 * π ^ 2 * v ^ 2) * (1 / v - 1 / p) := by
    rw [h.inv, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by have := hV m; push_cast; field_simp; ring
  have e' : -(2 * π ^ 2 * p * (1 * (1 - v / p) - (1 : ℤ)) ^ 2) + -(2 * π ^ 2 * v ^ 2) * (1 / v - 1 / p) = -(2 * π ^ 2 * v * 1 ^ 2) := by
    push_cast; field_simp; ring
  have s := Finset.sum_le_card_nsmul univ (fun m => fall (V m) 1) _ fun m _ => small (h.wide m)
  have c : (Fintype.card ι : ℝ) ≤ 2 ^ 25 := by exact_mod_cast h.few
  rw [Finset.card_univ, nsmul_eq_mul] at s
  linarith [small h.prior]
theorem noise_wave (hV : ∀ k, 0 < V k) (c : ι → ℝ) (u : ℝ) (T : Finset ι) : ∀ A : ℝ, |A| ≤ 1 →
    mean (indep fun k => gauss √(V k)) (fun z => .ofReal (1 + A * cos (2 * π * (∑ m ∈ T, c m * z m + u)))) =
      .ofReal (1 + A * (∏ m ∈ T, chi (V m) (c m)) * cos (2 * π * u)) := by
  induction T using Finset.induction_on with
  | empty => intro A _; simp
  | insert k T hk ih =>
    intro A hA
    rw [Finset.prod_insert hk, ← mul_assoc, ← ih _ (by
      rw [abs_mul, abs_of_nonneg (chi_nonneg ..)]; exact mul_le_one₀ hA (chi_nonneg ..) (chi_le_one (hV k) _))]
    conv_lhs => rw [indep_update _ k, mean_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [mean_map, ← mean_wave (hV k) hA]
    refine congrArg _ (funext fun w => ?_)
    rw [Finset.sum_insert hk, update_self, Finset.sum_congr rfl fun m hm => by rw [update_of_ne (ne_of_mem_of_not_mem hm hk)], add_assoc]
theorem seen_wave (h : Facts p V v g) (k u : ℝ) : mean (seen p V) (fun y => .ofReal (1 + cos (2 * π * (k * centre V v y + u)))) =
    .ofReal (1 + spin p V v k * cos (2 * π * u)) := by
  have hv : 0 < v := by linarith [h.post.1]
  have hV (m) : 0 < V m := by linarith [h.wide m]
  have e (s : ℤ) (z : ι → ℤ) : k * centre V v (fun m => s + z m) + u = ∑ m, k * (v / V m) * z m + (k * (1 - v / p) * s + u) := by
    rw [show 1 - v / p = v * ∑ m, 1 / V m by rw [show ∑ m, 1 / V m = 1 / v - 1 / p by linarith [h.inv]]; field_simp, centre, ← add_assoc]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact congrArg (· + u) (Finset.sum_congr rfl fun m _ => by push_cast; ring)
  have n (x) := noise_wave hV (fun m => k * (v / V m)) x univ 1 (by simp)
  simp only [one_mul] at n
  simp only [seen, joint, mean_map, mean_bind, e, n]
  rw [mean_wave (by linarith [h.prior]) (by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => chi_nonneg ..)]
    exact Finset.prod_le_one₀ (fun _ _ => chi_nonneg ..) fun m _ => chi_le_one (hV m) _), spin, mul_comm (chi ..)]
theorem total_eq (h : Facts p V v g) (r : ℤ) : total p V v g r = .ofReal (√g * √(2 * π) * level p V v g r) := by
  have s := sqrt_pos.2 (show 0 < g by linarith [h.gap.1])
  rw [level, mul_div_cancel₀ _ (by positivity), ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mean_le _ fun y _ => ENNReal.ofReal_le_ofReal (theta_le_zero s _))
theorem total_emod (r : ℤ) : total p V v g (r % 64) = total p V v g r := by
  have : ((r % 64 : ℤ) : ℝ) + 64 * ((r / 64 : ℤ) : ℝ) = r := by exact_mod_cast Int.emod_add_mul_ediv r 64
  refine congrArg (mean _) (funext fun y => ?_)
  rw [← theta_add_int _ _ (r / 64)]
  congr 2; linarith
theorem mean_real_le {α : Type} (P : PMF α) {f f' : α → ℝ} {a b F F' : ℝ} (f0 : ∀ y, 0 ≤ f y) (f0' : ∀ y, 0 ≤ f' y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (F0 : 0 ≤ F) (F0' : 0 ≤ F') (e : mean P (fun y => .ofReal (f y)) = .ofReal F) (e' : mean P (fun y => .ofReal (f' y)) = .ofReal F')
    (h : ∀ y, f y + a ≤ f' y + b) : F + a ≤ F' + b := by
  have := mean_mono P (g := fun y => .ofReal (f y) + .ofReal a) (g' := fun y => .ofReal (f' y) + .ofReal b) fun y _ => by
    rw [← ENNReal.ofReal_add (f0 y) ha, ← ENNReal.ofReal_add (f0' y) hb]; exact ENNReal.ofReal_le_ofReal (h y)
  rwa [mean_add_const, mean_add_const, e, e', ← ENNReal.ofReal_add F0 ha, ← ENNReal.ofReal_add F0' hb,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg F0' hb)] at this
theorem level_near (h : Facts p V v g) (r : ℤ) :
    |level p V v g r - (1 + ∑ k ∈ range 32, height p V v g (k + 1) * cos (2 * π * ((k + 1) / 64 * r)))| ≤ 1 / 10 ^ 10 := by
  have hg : 0 < g := by linarith [h.gap.1]
  have s := sqrt_pos.2 hg
  have c0 : 0 < √g * √(2 * π) := by positivity
  have w (k : ℝ) : 0 ≤ 2 * fall g k := (mul_pos two_pos (fall_pos ..)).le
  have one (x : ℝ) : 0 ≤ 1 + cos x := by linarith [neg_one_le_cos x]
  have two (k x : ℝ) : 0 ≤ 1 + spin p V v k * cos x := by nlinarith [neg_one_le_cos x, spin_nonneg (p := p) (V := V) (v := v) k, spin_le_one h k]
  have τ : 3 * fall g ((32 : ℕ) + 1) ≤ 1 / 10 ^ 10 := by
    have : fall g ((32 : ℕ) + 1) ≤ 2⁻¹ ^ 38 := exp_le_half_pow 38 (by push_cast; nlinarith [pi_sq_gt, h.gap.1])
    linarith
  have near (y) := abs_le.1 ((theta_near hg 32 (by push_cast; nlinarith [pi_sq_gt, h.gap.1]) (r / 64 + centre V v y)).trans τ)
  have e : mean (seen p V) (fun y => .ofReal (theta √g (r / 64 + centre V v y) / (√g * √(2 * π)))) = .ofReal (level p V v g r) := by
    simp only [ENNReal.ofReal_div_of_pos c0, div_eq_mul_inv (_ : ℝ≥0∞), mean_mul_const]
    rw [← total, total_eq h, ENNReal.ofReal_mul c0.le, mul_right_comm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 c0).ne' ENNReal.ofReal_ne_top, one_mul]
  have e' : mean (seen p V) (fun y => .ofReal (∑ k ∈ range 32, 2 * fall g (k + 1) * (1 + cos (2 * π * ((k + 1) * centre V v y + (k + 1) / 64 * r))))) =
      .ofReal (∑ k ∈ range 32, 2 * fall g (k + 1) * (1 + spin p V v (k + 1) * cos (2 * π * ((k + 1) / 64 * r)))) := by
    simp only [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (w _) (one _), ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (w _) (two ..),
      ENNReal.ofReal_mul (w _), mean_sum, mean_mul, seen_wave h]
  have S : 0 ≤ ∑ k ∈ range 32, 2 * fall g (k + 1) := Finset.sum_nonneg fun _ _ => w _
  have f0 (y) := (div_pos (theta_pos s (r / 64 + centre V v y)) c0).le
  have L0 : 0 ≤ level p V v g r := div_nonneg ENNReal.toReal_nonneg c0.le
  have split (y) : ∑ k ∈ range 32, 2 * fall g (k + 1) * (1 + cos (2 * π * ((k + 1) * centre V v y + (k + 1) / 64 * r))) =
      ∑ k ∈ range 32, 2 * fall g (k + 1) + ∑ k ∈ range 32, 2 * fall g (k + 1) * cos (2 * π * ((k + 1) * (r / 64 + centre V v y))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [mul_add, mul_one]; congr 4; ring
  have up := mean_real_le _ f0 (fun y => Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (one _)) S (b := 1 + 1 / 10 ^ 10) (by norm_num) L0
    (Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (two ..)) e e' fun y => by rw [split]; linarith [(near y).2]
  have down := mean_real_le _ (fun y => Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (one _)) f0 zero_le_one (add_nonneg S (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 10))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (two ..)) L0 e' e fun y => by rw [split]; linarith [(near y).1]
  simp only [mul_add (2 * fall _ _) 1, mul_one, Finset.sum_add_distrib, ← mul_assoc (2 * fall _ _)] at up down
  exact abs_le.2 ⟨by unfold height; linarith, by unfold height; linarith⟩
theorem level_mem (h : Facts p V v g) {ε : ℝ} (hε : ∑ k ∈ range 32, height p V v g (k + 1) ≤ ε) (r : ℤ) :
    |level p V v g r - 1| ≤ ε + 1 / 10 ^ 10 := by
  have a := abs_le.1 (level_near h r)
  have b := abs_le.1 ((Finset.abs_sum_le_sum_abs (fun k : ℕ => height p V v g (k + 1) * cos (2 * π * ((k + 1) / 64 * r))) (range 32)).trans
    ((Finset.sum_le_sum fun k _ => by
      rw [abs_mul, abs_of_nonneg (height_nonneg _)]; exact mul_le_of_le_one_right (height_nonneg _) (abs_cos_le_one _)).trans hε))
  exact abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
/-- A trial is kept often enough. -/
theorem keeps_one (h : Facts p V v g) (hε : ∑ k ∈ range 32, height p V v g (k + 1) ≤ 1 / 1000) (r : ℤ) :
    1 / 32 ≤ (trial p V v g r).map (·.2) true := by
  have s := sqrt_pos.2 (show 0 < g by linarith [h.gap.1])
  have t := theta_pos s 0
  have lo : 0.0353 ≤ √g := le_sqrt_of_sq_le (by linarith [h.gap.1])
  have hi : theta √g 0 ≤ √(2 * π) * 1.1 := by
    have d : delta 1 ≤ 0.1 := (delta_le_rpow (k := 4) one_pos (by nlinarith [pi_sq_gt]) (by nlinarith [pi_sq_gt, log_two_lt_d9])).trans
      (by rw [rpow_neg zero_le_two, show (4 : ℝ) = (4 : ℕ) by norm_num, rpow_natCast]; norm_num)
    have := (theta_mem one_pos le_rfl 0).2
    refine le_trans ((summable_rho s 0).tsum_le_tsum (fun j => exp_le_exp.2 ?_) (summable_rho one_pos 0)) (this.trans ?_)
    · rw [neg_div, neg_div, neg_le_neg_iff, sq_sqrt (by linarith [h.gap.1])]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [h.gap.1]) (by linarith [h.gap.2])
    · rw [one_mul]; gcongr; linarith
  have L : 0.0345 ≤ √g * level p V v g r := by nlinarith [(abs_le.1 (level_mem h hε r)).1]
  rw [trial, marked_rate _ fun x => chance_le h _, rate_eq h, total_eq h, ← ENNReal.ofReal_div_of_pos t,
    show (1 / 32 : ℝ≥0∞) = .ofReal (1 / 32) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ t).2 ?_)
  nlinarith [mul_le_mul_of_nonneg_right L (sqrt_nonneg (2 * π)), sqrt_nonneg (2 * π)]

end Glaze.Game.Grid
