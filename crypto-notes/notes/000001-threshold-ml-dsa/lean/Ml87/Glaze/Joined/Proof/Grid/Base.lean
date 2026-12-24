import Ml87.Glaze.Centred.Game.Proof.GridRenyi
/-! # The map from the grid to the estimates, down to narrower keys -/
noncomputable section
namespace Glaze.Game.Grid.Narrow
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (rho_sqrt tsum_rho join)
open Finset (univ range)
open scoped ENNReal
variable {ι : Type} [Fintype ι] {p : ℝ} {V : ι → ℝ} {v g : ℝ}

/-- A prior variance `p`, noises `V`, the variance `v` given the estimates, and the gap `g`. -/
structure Facts (p : ℝ) (V : ι → ℝ) (v g : ℝ) : Prop where
  gap : 1 / 4000 ≤ g ∧ g ≤ 1 / 500
  post : 0.2 ≤ v ∧ v ≤ 1.01
  inv : 1 / v = 1 / p + ∑ k, 1 / V k
  prior : 1 ≤ p
  wide : ∀ k, 1.6 ≤ V k
  few : Fintype.card ι ≤ 2 ^ 25
theorem square (h : Facts p V v g) (y : ι → ℤ) (s : ℝ) : rho √p s * ∏ k, rho √(V k) (y k - s) =
    exp (centre V v y ^ 2 / (2 * v) - ∑ k, (y k : ℝ) ^ 2 / (2 * V k)) * rho √v (s - centre V v y) := by
  have hv : 0 < v := by linarith [h.post.1]
  have hP : 0 < p := by linarith [h.prior]
  have hU (k) : 0 < V k := by linarith [h.wide k]
  simp only [rho_sqrt hP.le, rho_sqrt (hU _).le, rho_sqrt hv.le]
  rw [← exp_sum, ← exp_add, ← exp_add]
  congr 1
  have e (k) : -((y k : ℝ) - s) ^ 2 / (2 * V k) = -((y k : ℝ) ^ 2 / (2 * V k)) + s * ((y k : ℝ) / V k) - s ^ 2 / 2 * (1 / V k) := by
    have := hU k; field_simp; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [show ∑ k, 1 / V k = 1 / v - 1 / p by linarith [h.inv], centre]
  generalize ∑ k, (y k : ℝ) / V k = S1
  generalize ∑ k, (y k : ℝ) ^ 2 / (2 * V k) = S2
  field_simp
  ring
theorem posterior (h : Facts p V v g) (y : ι → ℤ) (s : ℤ) : joint p V (y, s) = seen p V y * gauss √v (centre V v y) s := by
  have hv := sqrt_pos.2 (show 0 < v by linarith [h.post.1])
  have hP := sqrt_pos.2 (show 0 < p by linarith [h.prior])
  have hU (k) := sqrt_pos.2 (show 0 < V k by linarith [h.wide k])
  have tP := theta_pos hP 0
  have tU (k) := theta_pos (hU k) 0
  have tT : 0 < ∏ k, theta √(V k) 0 := Finset.prod_pos fun k _ => tU k
  have ht := theta_pos hv (centre V v y)
  set K := exp (centre V v y ^ 2 / (2 * v) - ∑ k, (y k : ℝ) ^ 2 / (2 * V k)) / (theta √p 0 * ∏ k, theta √(V k) 0) with hK
  have K0 : 0 ≤ K := by positivity
  have hj (s : ℤ) : joint p V (y, s) = .ofReal K * .ofReal (rho √v (s - centre V v y)) := by
    simp only [joint_apply, gauss_apply hP.ne', gauss_apply (hU _).ne']
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => div_nonneg (rho_pos _ _).le (tU k).le,
      ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le tP.le), ← ENNReal.ofReal_mul K0, Finset.prod_div_distrib, div_mul_div_comm]
    simp only [sub_zero, Int.cast_sub]
    rw [square h y s, hK, div_mul_eq_mul_div]
  have marginal : seen p V y = ∑' s : ℤ, joint p V (y, s) := by
    rw [seen, PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single y]
    exacts [tsum_congr fun s => if_pos rfl, fun y' hy => ENNReal.tsum_eq_zero.2 fun s => if_neg hy.symm]
  simp only [marginal, hj]
  rw [ENNReal.tsum_mul_left, tsum_rho hv.ne', gauss_apply hv.ne', mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']

theorem rate_eq (h : Facts p V v g) (r : ℤ) : mean ((seen p V).bind fun y => (gauss √g (r / 64 + centre V v y)).map (y, ·))
    (fun x => .ofReal (theta √g (r / 64 + centre V v x.1) / theta √g 0)) = total p V v g r / .ofReal (theta √g 0) := by
  have t := theta_pos (sqrt_pos.2 (show 0 < g by linarith [h.gap.1])) 0
  simp only [mean_bind, mean_map, mean_const, ENNReal.ofReal_div_of_pos t, total]
  simp only [div_eq_mul_inv (_ : ℝ≥0∞), mean_mul_const]
theorem chance_le (h : Facts p V v g) (u : ℝ) : ENNReal.ofReal (theta √g u / theta √g 0) ≤ 1 :=
  have s := sqrt_pos.2 (show 0 < g by linarith [h.gap.1])
  ENNReal.ofReal_le_one.2 ((div_le_one (theta_pos s 0)).2 (theta_le_zero s u))
theorem kept_apply (h : Facts p V v g) (r : ℤ) (y : ι → ℤ) (j : ℤ) : kept p V v g r (y, j) =
    seen p V y * .ofReal (rho √g (j - (r / 64 + centre V v y))) / total p V v g r := by
  have s := sqrt_pos.2 (show 0 < g by linarith [h.gap.1])
  have t0 := (ENNReal.ofReal_pos.2 (theta_pos s 0)).ne'
  have tu := theta_pos s (r / 64 + centre V v y)
  have pos : total p V v g r ≠ 0 := fun h0 => by
    obtain ⟨y, hy⟩ := (seen p V).support_nonempty
    exact mul_ne_zero hy (ENNReal.ofReal_pos.2 (theta_pos s _)).ne' (ENNReal.tsum_eq_zero.1 h0 y)
  rw [kept, trial, marked_kept _ (fun x => chance_le h _) (by rw [rate_eq h]; simp [pos]), rate_eq h, pair_apply,
    gauss_apply s.ne', mul_assoc (seen p V y), ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) tu).le, div_mul_div_cancel₀ tu.ne',
    ENNReal.ofReal_div_of_pos (theta_pos s 0), ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl t0), mul_assoc, mul_div_assoc,
    ← mul_div_assoc (_ / _), ENNReal.div_mul_cancel t0 ENNReal.ofReal_ne_top]

theorem spin_le_one (h : Facts p V v g) (k : ℝ) : spin p V v k ≤ 1 :=
  mul_le_one₀ (chi_le_one (by linarith [h.prior]) _) (Finset.prod_nonneg fun _ _ => chi_nonneg ..)
    (Finset.prod_le_one₀ (fun _ _ => chi_nonneg ..) fun m _ => chi_le_one (by linarith [h.wide m]) _)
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
  have : fall p 1 ≤ 2⁻¹ ^ 28 := exp_le_half_pow 28 (by push_cast; nlinarith [pi_sq_gt, h.prior])
  linarith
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
theorem level_near (h : Facts p V v g) (r : ℤ) :
    |level p V v g r - (1 + ∑ k ∈ range 128, height p V v g (k + 1) * cos (2 * π * ((k + 1) / 64 * r)))| ≤ 1 / 10 ^ 10 := by
  have hg : 0 < g := by linarith [h.gap.1]
  have s := sqrt_pos.2 hg
  have c0 : 0 < √g * √(2 * π) := by positivity
  have w (k : ℝ) : 0 ≤ 2 * fall g k := (mul_pos two_pos (fall_pos ..)).le
  have one (x : ℝ) : 0 ≤ 1 + cos x := by linarith [neg_one_le_cos x]
  have two (k x : ℝ) : 0 ≤ 1 + spin p V v k * cos x := by nlinarith [neg_one_le_cos x, spin_nonneg (p := p) (V := V) (v := v) k, spin_le_one h k]
  have τ : 3 * fall g ((128 : ℕ) + 1) ≤ 1 / 10 ^ 10 := by
    have : fall g ((128 : ℕ) + 1) ≤ 2⁻¹ ^ 38 := exp_le_half_pow 38 (by push_cast; nlinarith [pi_sq_gt, h.gap.1])
    linarith
  have near (y) := abs_le.1 ((theta_near hg 128 (by push_cast; nlinarith [pi_sq_gt, h.gap.1]) (r / 64 + centre V v y)).trans τ)
  have e : mean (seen p V) (fun y => .ofReal (theta √g (r / 64 + centre V v y) / (√g * √(2 * π)))) = .ofReal (level p V v g r) := by
    simp only [ENNReal.ofReal_div_of_pos c0, div_eq_mul_inv (_ : ℝ≥0∞), mean_mul_const]
    rw [← total, total_eq h, ENNReal.ofReal_mul c0.le, mul_right_comm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 c0).ne' ENNReal.ofReal_ne_top, one_mul]
  have e' : mean (seen p V) (fun y => .ofReal (∑ k ∈ range 128, 2 * fall g (k + 1) * (1 + cos (2 * π * ((k + 1) * centre V v y + (k + 1) / 64 * r))))) =
      .ofReal (∑ k ∈ range 128, 2 * fall g (k + 1) * (1 + spin p V v (k + 1) * cos (2 * π * ((k + 1) / 64 * r)))) := by
    simp only [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (w _) (one _), ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (w _) (two ..),
      ENNReal.ofReal_mul (w _), mean_sum, mean_mul, seen_wave h]
  have S : 0 ≤ ∑ k ∈ range 128, 2 * fall g (k + 1) := Finset.sum_nonneg fun _ _ => w _
  have f0 (y) := (div_pos (theta_pos s (r / 64 + centre V v y)) c0).le
  have L0 : 0 ≤ level p V v g r := div_nonneg ENNReal.toReal_nonneg c0.le
  have split (y) : ∑ k ∈ range 128, 2 * fall g (k + 1) * (1 + cos (2 * π * ((k + 1) * centre V v y + (k + 1) / 64 * r))) =
      ∑ k ∈ range 128, 2 * fall g (k + 1) + ∑ k ∈ range 128, 2 * fall g (k + 1) * cos (2 * π * ((k + 1) * (r / 64 + centre V v y))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [mul_add, mul_one]; congr 4; ring
  have up := mean_real_le _ f0 (fun y => Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (one _)) S (b := 1 + 1 / 10 ^ 10) (by norm_num) L0
    (Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (two ..)) e e' fun y => by rw [split]; linarith [(near y).2]
  have down := mean_real_le _ (fun y => Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (one _)) f0 zero_le_one (add_nonneg S (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 10))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (w _) (two ..)) L0 e' e fun y => by rw [split]; linarith [(near y).1]
  simp only [mul_add (2 * fall _ _) 1, mul_one, Finset.sum_add_distrib, ← mul_assoc (2 * fall _ _)] at up down
  exact abs_le.2 ⟨by unfold height; linarith, by unfold height; linarith⟩
theorem level_mem (h : Facts p V v g) {ε : ℝ} (hε : ∑ k ∈ range 128, height p V v g (k + 1) ≤ ε) (r : ℤ) :
    |level p V v g r - 1| ≤ ε + 1 / 10 ^ 10 := by
  have a := abs_le.1 (level_near h r)
  have b := abs_le.1 ((Finset.abs_sum_le_sum_abs (fun k : ℕ => height p V v g (k + 1) * cos (2 * π * ((k + 1) / 64 * r))) (range 128)).trans
    ((Finset.sum_le_sum fun k _ => by
      rw [abs_mul, abs_of_nonneg (height_nonneg _)]; exact mul_le_of_le_one_right (height_nonneg _) (abs_cos_le_one _)).trans hε))
  exact abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
theorem mapped_eq (h : Facts p V v g) (hε : ∑ k ∈ range 128, height p V v g (k + 1) ≤ 1 / 20) (y : ι → ℤ) (s : ℤ) :
    mapped p V v g (y, s) = joint p V (y, s) * .ofReal (ratio p V v g (centre V v y) s) := by
  have hg : 0 < g := by linarith [h.gap.1]
  have hv : 0 < v := by linarith [h.post.1]
  have hL : 0 < 4096 * (v - g) := by linarith [h.gap.2, h.post.1]
  have lv (e : ℤ) : 1 / 2 ≤ level p V v g e := by linarith [(abs_le.1 (level_mem h hε e)).1]
  have lp (e : ℤ) : 0 < level p V v g e := by linarith [lv e]
  have tL := theta_pos (sqrt_pos.2 hL) 0
  have tV := theta_pos (sqrt_pos.2 hv) (centre V v y)
  have m : mapped p V v g (y, s) = ∑' e : ℤ, gauss √(4096 * (v - g)) 0 e *
      (seen p V y * .ofReal (rho √g (s - e / 64 - centre V v y)) / total p V v g (e % 64)) := by
    rw [mapped, PMF.bind_apply]
    refine tsum_congr fun e => congrArg _ ?_
    rw [PMF.map_apply, tsum_eq_single (y, s - e / 64), if_pos (by simp), kept_apply h]
    · have : ((e % 64 : ℤ) : ℝ) + 64 * ((e / 64 : ℤ) : ℝ) = e := by exact_mod_cast Int.emod_add_mul_ediv e 64
      congr 4; push_cast at this ⊢; linarith
    · refine fun d hd => if_neg fun q => hd ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 q
      exact Prod.ext h1.symm (by simp only at h2 ⊢; omega)
  rw [m, posterior h, ratio]
  generalize centre V v y = c at *
  have hR := rho_pos √v (s - c)
  have term (e : ℤ) : gauss √(4096 * (v - g)) 0 e * (seen p V y * .ofReal (rho √g (s - e / 64 - c)) / total p V v g (e % 64)) =
      seen p V y * .ofReal (rho √v (s - c) / (theta √(4096 * (v - g)) 0 * (√g * √(2 * π))) *
        (rho √(4096 * (v - g) * g / v) (e - 64 * (v - g) * (s - c) / v) / level p V v g e)) := by
    have j := join hL hg (1 / 64) (s - c) e
    have := lp e
    rw [show g + (1 / 64) ^ 2 * (4096 * (v - g)) = v by ring, show (s : ℝ) - c - 1 / 64 * e = s - e / 64 - c by ring,
      show 1 / 64 * (4096 * (v - g)) * (s - c) / v = 64 * (v - g) * (s - c) / v by ring] at j
    rw [total_emod, total_eq h, gauss_apply (sqrt_pos.2 hL).ne', mul_div_assoc, mul_left_comm, ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) tL).le, sub_zero, div_mul_div_comm, j, div_mul_div_comm, mul_assoc (theta _ _)]
  have sum : Summable fun e : ℤ => rho √(4096 * (v - g) * g / v) (e - 64 * (v - g) * (s - c) / v) / level p V v g e :=
    .of_nonneg_of_le (fun e => (div_pos (rho_pos _ _) (lp e)).le) (fun e => div_le_div_of_nonneg_left (rho_pos _ _).le (by norm_num) (lv e))
      ((summable_rho (by positivity) _).div_const _)
  simp only [term]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun e => mul_nonneg (by positivity) (div_pos (rho_pos _ _) (lp e)).le)
    (sum.mul_left _), tsum_mul_left, gauss_apply (sqrt_pos.2 hv).ne', mul_assoc (seen p V y), ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (_ / theta _ c), div_mul_div_cancel₀ tV.ne']

/-- A trial is kept often enough. -/
theorem keeps_one (h : Facts p V v g) (hε : ∑ k ∈ range 128, height p V v g (k + 1) ≤ 1 / 20) (r : ℤ) :
    1 / 32 ≤ (trial p V v g r).map (·.2) true := by
  have hg : 0 < g := by linarith [h.gap.1]
  have s := sqrt_pos.2 hg
  have t := theta_pos s 0
  have lo : 0.0158 ≤ √g := le_sqrt_of_sq_le (by linarith [h.gap.1])
  have r2 : 2.5 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  have hi : theta √g 0 ≤ 1.01 := by
    have V0 : 0 < 1 / (4 * π ^ 2 * g) := by positivity
    have V1 : 12 ≤ 1 / (4 * π ^ 2 * g) := by rw [le_div_iff₀ (by positivity)]; nlinarith [pi_lt_d2, pi_pos, h.gap.2, mul_pos pi_pos pi_pos]
    have := theta_le_fall (V := 1 / (4 * π ^ 2 * g)) (by linarith) (t := 0) 0 (by norm_num)
    rw [show (2 * π * √(1 / (4 * π ^ 2 * g)))⁻¹ = √g by
      rw [sqrt_div zero_le_one, sqrt_one, sqrt_mul (by positivity), show 4 * π ^ 2 = (2 * π) ^ 2 by ring, sqrt_sq (by positivity)]; field_simp] at this
    have f : fall (1 / (4 * π ^ 2 * g)) 1 ≤ 2⁻¹ ^ 10 := exp_le_half_pow 10 (by push_cast; nlinarith [pi_sq_gt])
    simp only [Int.cast_zero, sub_zero, abs_zero, show ∀ W, fall W 0 = 1 by simp [fall]] at this
    linarith
  have L : 0.0149 ≤ √g * level p V v g r := by nlinarith [(abs_le.1 (level_mem h hε r)).1]
  rw [trial, marked_rate _ fun x => chance_le h _, rate_eq h, total_eq h, ← ENNReal.ofReal_div_of_pos t,
    show (1 / 32 : ℝ≥0∞) = .ofReal (1 / 32) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ t).2 ?_)
  nlinarith [mul_le_mul L r2 (by norm_num) (by linarith)]

end Glaze.Game.Grid.Narrow
