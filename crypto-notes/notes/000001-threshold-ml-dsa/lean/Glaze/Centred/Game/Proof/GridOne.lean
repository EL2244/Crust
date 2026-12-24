import Glaze.Centred.Game.Proof.GridSum
import Common.Tools.GaussReject
-- A copy of `Glaze.Game.Proof.GridOne` for lists of rows, files and three widths.
/-! # One coefficient of the map from the grid to the estimates, at real variances -/
noncomputable section
namespace Glaze.Game.Grid
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (keep bell keep_le_one rho_sqrt tsum_rho mean_tsum grid_sum)
open Finset (univ)
open scoped ENNReal
variable {ι α : Type} [Fintype ι]

/-! ## Trials -/
/-- A draw from `P`, with a bit that is set with the chance `acc`. -/
def marked (P : PMF α) (acc : α → ℝ≥0∞) : PMF (α × Bool) := P.bind fun a => (biased (acc a)).map (a, ·)
theorem marked_rate (P : PMF α) {acc : α → ℝ≥0∞} (h : ∀ a, acc a ≤ 1) : (marked P acc).map (·.2) true = mean P acc := by
  rw [← mean_ind_eq]; simp [marked, mean_biased, min_eq_left (h _)]
theorem marked_kept (P : PMF α) {acc : α → ℝ≥0∞} (h : ∀ a, acc a ≤ 1) (h0 : mean P acc ≠ 0) (a : α) :
    (given (marked P acc) (·.2)).map (·.1) a = P a * acc a * (mean P acc)⁻¹ := by
  have rate : (marked P acc).toOuterMeasure {x | x.2} = mean P acc := by
    rw [← marked_rate P h, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  have := mul_mean_given (marked P acc) (·.2) fun x => ind (x.1 = a)
  have top : mean P acc ≠ ⊤ := mean_ne_top P h
  rw [rate] at this
  rw [← mean_ind_eq, mean_map, mul_comm, ← ENNReal.div_eq_inv_mul, ENNReal.eq_div_iff h0 top, this]
  simp only [marked, mean_bind, mean_map, mean_biased, min_eq_left (h _)]
  rw [mean, tsum_eq_single a fun b hb => by simp [hb]]
  simp

/-! ## The piece given the bare estimates -/
variable (p : ℝ) (V : ι → ℝ) (v g a : ℝ)
/-- A prior variance `p`, noises `V`, the variance `v` given the estimates, the gap `g`, and the least variance `a` in a sum over one noise. -/
structure Facts : Prop where
  gap : 1 / 500 ≤ g ∧ g ≤ 1
  post : 2 ≤ v ∧ v + 2 ≤ p
  inv : 1 / v = 1 / p + ∑ k, 1 / V k
  wide : ∀ k, 4 ≤ V k
  first : 0 < a ∧ ∀ k, 1 / V k + (v / V k) ^ 2 / g ≤ 1 / a
def joint : PMF ((ι → ℤ) × ℤ) := (gauss √p).bind fun s => (indep fun k => gauss √(V k)).map fun z => (fun k => s + z k, s)
def seen : PMF (ι → ℤ) := (joint p V).map (·.1)
def centre (y : ι → ℤ) : ℝ := v * ∑ k, y k / V k
def trial (r : ℤ) : PMF (((ι → ℤ) × ℤ) × Bool) :=
  marked ((seen p V).bind fun y => (gauss √g (r / 64 + centre V v y)).map (y, ·))
    fun x => .ofReal (theta √g (r / 64 + centre V v x.1) / theta √g 0)
def kept (r : ℤ) : PMF ((ι → ℤ) × ℤ) := (given (trial p V v g r) (·.2)).map (·.1)
def mapped : PMF ((ι → ℤ) × ℤ) :=
  (gauss √(4096 * (v - g))).bind fun e => (kept p V v g (e % 64)).map fun d => (d.1, e / 64 + d.2)
/-- The sum of all weights at the fraction `r/64`. -/
def total (r : ℤ) : ℝ≥0∞ := mean (seen p V) fun y => .ofReal (theta √g (r / 64 + centre V v y))
variable {p V v g a}

theorem pair_apply {β : Type} (P : PMF α) (f : α → PMF β) (x : α) (y : β) : (P.bind fun a => (f a).map (a, ·)) (x, y) = P x * f x y := by
  rw [PMF.bind_apply, tsum_eq_single x fun a ha => by simp [PMF.map_apply, ha.symm], PMF.map_apply,
    tsum_eq_single y fun b hb => by simp [hb.symm], if_pos rfl]
theorem joint_apply (y : ι → ℤ) (s : ℤ) : joint p V (y, s) = gauss √p 0 s * ∏ k, gauss √(V k) 0 (y k - s) := by
  rw [joint, PMF.bind_apply, tsum_eq_single s fun a ha => by simp [PMF.map_apply, ha.symm], PMF.map_apply,
    tsum_eq_single (fun k => y k - s), if_pos (by simp), indep_apply]
  exact fun z hz => if_neg fun h => hz (funext fun k => eq_sub_of_add_eq' (congrFun (Prod.ext_iff.1 h).1 k).symm)
theorem square (h : Facts p V v g a) (y : ι → ℤ) (s : ℝ) : rho √p s * ∏ k, rho √(V k) (y k - s) =
    exp (centre V v y ^ 2 / (2 * v) - ∑ k, (y k : ℝ) ^ 2 / (2 * V k)) * rho √v (s - centre V v y) := by
  have hv : 0 < v := by linarith [h.post.1]
  have hP : 0 < p := by linarith [h.post.2]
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
theorem posterior (h : Facts p V v g a) (y : ι → ℤ) (s : ℤ) : joint p V (y, s) = seen p V y * gauss √v (centre V v y) s := by
  have hv := sqrt_pos.2 (show 0 < v by linarith [h.post.1])
  have hP := sqrt_pos.2 (show 0 < p by linarith [h.post.1, h.post.2])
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

/-! ## The sum of the weights -/
theorem total_near (h : Facts p V v g a) (r : ℤ) :
    Near (keep a * keep 2 ^ (2 * Fintype.card ι + 3)) (total p V v g r) (.ofReal (√g * √(2 * π))) := by
  have hv : 0 < v := by linarith [h.post.1]
  have hg : 0 < g := by linarith [h.gap.1]
  have hP : 0 < p := by linarith [h.post.2]
  have hi := h.inv
  have hS : 0 ≤ ∑ k, 1 / V k := Finset.sum_nonneg fun k _ => by have := h.wide k; positivity
  have e1 : ∑ k, v ^ 2 / V k = v ^ 2 * ∑ k, 1 / V k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 (s : ℤ) (z : ι → ℤ) : centre V v (fun k => s + z k) = (v * ∑ k, 1 / V k) * s + ∑ k, v / V k * z k := by
    rw [centre, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have e3 : total p V v g r = .ofReal √g * ∑' j : ℤ, mean (gauss √p) fun s => mean (indep fun k => gauss √(V k)) fun z =>
      bell g (j - r / 64 - (v * ∑ k, 1 / V k) * s - ∑ k, v / V k * z k) := by
    rw [total, seen, mean_map, joint, mean_bind, ← mean_tsum, ← mean_mul]
    refine congrArg _ (funext fun s => ?_)
    rw [mean_map, ← mean_tsum, ← mean_mul]
    refine congrArg _ (funext fun z => ?_)
    rw [← tsum_rho (sqrt_pos.2 hg).ne', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [bell, ← ENNReal.ofReal_mul (sqrt_nonneg _), mul_div_cancel₀ _ (sqrt_pos.2 hg).ne', e2]
    congr 2; ring
  have hints := noises V h.wide hg h.first.1 h.first.2
  rw [e1] at hints
  generalize ∑ k, 1 / V k = S at *
  have e4 : v * S * p = p - v := by rw [show S = 1 / v - 1 / p by linarith]; field_simp
  have hD : 0 < g + v ^ 2 * S := by positivity
  have piece := smooth (v := p) (c := v * S) (a := 2) hD two_pos (le_trans (by
    rw [hi, add_le_add_iff_left, div_le_iff₀ hD]; nlinarith [mul_nonneg hS hg.le]) (one_div_le_one_div_of_le two_pos h.post.1))
    two_pos (by linarith [h.post.2])
  rw [show g + v ^ 2 * S + (v * S) ^ 2 * p = g + p - v by linear_combination (v * S + 1) * e4] at piece
  have last := (flat_near (v := g + p - v) two_pos (by linarith [h.post.2]) (r / 64)).mul (.ofReal √(2 * π))
  rw [← sum_bell (by linarith [h.post.2]), mul_one] at last
  rw [e3, ENNReal.ofReal_mul (sqrt_nonneg _)]
  refine (((Near.tsum fun j : ℤ => (Near.mean _ fun s : ℤ => hints _).trans (piece _)).trans last).mul _).mono (le_of_eq ?_)
  ring
theorem rate_eq (h : Facts p V v g a) (r : ℤ) : mean ((seen p V).bind fun y => (gauss √g (r / 64 + centre V v y)).map (y, ·))
    (fun x => .ofReal (theta √g (r / 64 + centre V v x.1) / theta √g 0)) = total p V v g r / .ofReal (theta √g 0) := by
  have t := theta_pos (sqrt_pos.2 (show 0 < g by linarith [h.gap.1])) 0
  simp only [mean_bind, mean_map, mean_const, ENNReal.ofReal_div_of_pos t, total]
  simp only [div_eq_mul_inv (_ : ℝ≥0∞), mean_mul_const]
theorem chance_le (h : Facts p V v g a) (u : ℝ) : ENNReal.ofReal (theta √g u / theta √g 0) ≤ 1 :=
  have s := sqrt_pos.2 (show 0 < g by linarith [h.gap.1])
  ENNReal.ofReal_le_one.2 ((div_le_one (theta_pos s 0)).2 (theta_le_zero s u))
theorem kept_apply (h : Facts p V v g a) (r : ℤ) (y : ι → ℤ) (j : ℤ) : kept p V v g r (y, j) =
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

/-- The true masses are covered by those of the map. -/
theorem covers_one (h : Facts p V v g a) (x : (ι → ℤ) × ℤ) :
    keep a * keep 2 ^ (2 * Fintype.card ι + 6) * joint p V x ≤ mapped p V v g x := by
  obtain ⟨y, s⟩ := x
  have hg : 0 < g := by linarith [h.gap.1]
  have hv : 0 < v := by linarith [h.post.1]
  have hB : ENNReal.ofReal (√g * √(2 * π)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have sum := grid_sum hg (show g < v by linarith [h.gap.2, h.post.1]) (centre V v y) s
  have k1 : keep 2 ≤ keep (4096 * (v - g) * g / v) := keep_mono two_pos (by
    rw [le_div_iff₀ hv]; nlinarith [h.gap.1, h.gap.2, h.post.1])
  have k2 : keep 2 ≤ keep v := keep_mono two_pos h.post.1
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
  rw [m, posterior h]
  refine (ENNReal.mul_le_mul_iff_right hB ENNReal.ofReal_ne_top).1 ?_
  have hs (e : ℤ) := (ENNReal.le_div_iff_mul_le (.inr hB) (.inr ENNReal.ofReal_ne_top)).2 (total_near h e).1
  generalize ENNReal.ofReal (√g * √(2 * π)) = B at hs sum ⊢
  calc _ = keep a * keep 2 ^ (2 * Fintype.card ι + 3) * seen p V y * (B * (keep 2 ^ 2 * keep 2 * gauss √v (centre V v y) s)) := by
        ring
    _ ≤ keep a * keep 2 ^ (2 * Fintype.card ι + 3) * seen p V y * ∑' e : ℤ, gauss √(4096 * (v - g)) 0 e *
          .ofReal (rho √g (s - e / 64 - centre V v y)) := by gcongr; exact le_trans (by gcongr) sum
    _ ≤ _ := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun e => ?_
        calc _ ≤ B / total p V v g (e % 64) * seen p V y * _ := by gcongr; exact hs _
          _ = _ := by simp only [div_eq_mul_inv (_ : ℝ≥0∞)]; ring
/-- A trial is kept often enough. -/
theorem keeps_one (h : Facts p V v g a) (k : .ofReal 0.9 ≤ keep a * keep 2 ^ (2 * Fintype.card ι + 3)) (r : ℤ) :
    1 / 32 ≤ (trial p V v g r).map (·.2) true := by
  have s := sqrt_pos.2 (show 0 < g by linarith [h.gap.1])
  have t := theta_pos s 0
  have lo : 0.04 ≤ √g := le_sqrt_of_sq_le (by linarith [h.gap.1])
  have hi : theta √g 0 ≤ √(2 * π) * 1.1 := by
    have d : delta 1 ≤ 0.1 := (delta_le_rpow (k := 4) one_pos (by nlinarith [pi_sq_gt]) (by nlinarith [pi_sq_gt, log_two_lt_d9])).trans
      (by rw [rpow_neg zero_le_two, show (4 : ℝ) = (4 : ℕ) by norm_num, rpow_natCast]; norm_num)
    have := (theta_mem one_pos le_rfl 0).2
    refine le_trans ((summable_rho s 0).tsum_le_tsum (fun j => exp_le_exp.2 ?_) (summable_rho one_pos 0)) (this.trans ?_)
    · rw [neg_div, neg_div, neg_le_neg_iff, sq_sqrt (by linarith [h.gap.1])]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [h.gap.1]) (by linarith [h.gap.2])
    · rw [one_mul]; gcongr; linarith
  rw [trial, marked_rate _ fun x => chance_le h _, rate_eq h,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 t).ne') (.inl ENNReal.ofReal_ne_top)]
  refine le_trans ?_ ((total_near h r).mono k).2
  rw [← ENNReal.ofReal_mul (by norm_num), show (1 / 32 : ℝ≥0∞) = .ofReal (1 / 32) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right lo (sqrt_nonneg (2 * π)), sqrt_nonneg (2 * π)])

end Glaze.Game.Grid
