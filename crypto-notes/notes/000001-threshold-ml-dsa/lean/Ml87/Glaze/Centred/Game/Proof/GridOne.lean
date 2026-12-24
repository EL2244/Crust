import Ml87.Glaze.Centred.Game.Proof.GridSum
import Ml87.Glaze.Common.Tools.GaussReject
-- A copy of `Glaze.Centred.Game.Proof.GridOne` at the constants of ML-DSA-87.
/-! # One coefficient of the map from the grid to the estimates, at real variances -/
noncomputable section
namespace Glaze.Game.Grid
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (rho_sqrt tsum_rho)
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
variable (p : ℝ) (V : ι → ℝ) (v g : ℝ)
/-- A prior variance `p`, noises `V`, the variance `v` given the estimates, and the gap `g`. -/
structure Facts : Prop where
  gap : 1 / 800 ≤ g ∧ g ≤ 1 / 500
  post : 0.4397 ≤ v ∧ v ≤ 1.01
  inv : 1 / v = 1 / p + ∑ k, 1 / V k
  prior : 1.6 ≤ p
  wide : ∀ k, 1.6 ≤ V k
  few : Fintype.card ι ≤ 2 ^ 25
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
variable {p V v g}

theorem pair_apply {β : Type} (P : PMF α) (f : α → PMF β) (x : α) (y : β) : (P.bind fun a => (f a).map (a, ·)) (x, y) = P x * f x y := by
  rw [PMF.bind_apply, tsum_eq_single x fun a ha => by simp [PMF.map_apply, ha.symm], PMF.map_apply,
    tsum_eq_single y fun b hb => by simp [hb.symm], if_pos rfl]
theorem joint_apply (y : ι → ℤ) (s : ℤ) : joint p V (y, s) = gauss √p 0 s * ∏ k, gauss √(V k) 0 (y k - s) := by
  rw [joint, PMF.bind_apply, tsum_eq_single s fun a ha => by simp [PMF.map_apply, ha.symm], PMF.map_apply,
    tsum_eq_single (fun k => y k - s), if_pos (by simp), indep_apply]
  exact fun z hz => if_neg fun h => hz (funext fun k => eq_sub_of_add_eq' (congrFun (Prod.ext_iff.1 h).1 k).symm)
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

/-! ## The sum of the weights -/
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

end Glaze.Game.Grid
