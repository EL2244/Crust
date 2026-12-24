import Cost.Proof.Short.Chain
import Common.Ladder.Proof.Deconvolve
import Common.Ladder.Proof.Wide
/-! # The last draw: a rest beside a stock coefficient, from the table for the residue -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Ladder Common.Gauss Finset Real
open Cost.Ladder (tail statDist_tabled both_tails)
open scoped ENNReal

/-! ## Shifts -/
theorem classMass_gauss_add {a : ℝ} (ha : a ≠ 0) (m : ℕ) (u : ℝ) (t x : ℤ) :
    classMass m (gauss a (u + t)) x = classMass m (gauss a u) (x - t) := by
  unfold classMass
  exact tsum_congr fun k => by rw [gauss_add_int ha]; congr 1; ring
theorem below_gauss_add {a : ℝ} (ha : a ≠ 0) (m : ℕ) (u : ℝ) (t x : ℤ) :
    below m (gauss a (u + t)) x = below m (gauss a u) (x - t) := by
  unfold below
  rw [classMass_gauss_add ha]
  congr 3
  funext k; rw [gauss_add_int ha]; congr 1; ring
theorem rest_add {a : ℝ} (ha : a ≠ 0) (u : ℝ) (t y : ℤ) : rest a (u + t) y = rest a u (y - t) := by
  have q := fun u : ℝ => quotient_apply (p := gauss a u) (η := 4) (classMass_gauss_ne_zero ha u _)
    (fun x => (logConcave_gauss ha u).below_mono (classMass_gauss_ne_zero ha u _) x)
  unfold rest
  rw [q, q, below_gauss_add ha, below_gauss_add ha]
  congr 3 <;> ring
theorem rest_map_add {a : ℝ} (ha : a ≠ 0) (u : ℝ) (t : ℤ) : (rest a u).map (· + t) = rest a (u + t) := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (x - t), if_pos (sub_add_cancel x t).symm, rest_add ha]
  intro y hy
  rw [if_neg fun h => hy (by rw [h, add_sub_cancel_right])]

/-! ## Tails of the rest -/
theorem slack_seven : slack 7 ≤ 1 / 2 ^ 15 := by
  have := slack_le 7 15 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith
theorem tail_rest' {a u : ℝ} (ha : 7 ≤ a) (hu : |u| ≤ 1) (T : ℕ) : tail (rest a u) T ≤ 20 * rho a T := by
  have h0 : a ≠ 0 := by linarith
  have s : slack a ≤ 1 / 2 ^ 15 := (Cost.Ladder.slack_anti (by norm_num) ha).trans slack_seven
  have k : (9 : ℝ≥0∞) * .ofReal (1 - slack a)⁻¹ ≤ 10 := by
    rw [show (9 : ℝ≥0∞) = .ofReal 9 by norm_num, show (10 : ℝ≥0∞) = .ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by norm_num at s ⊢; linarith)]; norm_num at s ⊢; linarith
  have r (x : ℤ) : rest a u x ≤ 10 * gauss a u x := by
    have h1 : rest a u x ≤ 9 * conv nine (rest a u) x := by
      exact_mod_cast (deconvolution.1 4 _ ((deconvolution.2 a u h0).2 _) (.inl (deconvolution.2 a u h0).1)).2.2.1 x
    refine h1.trans ((mul_le_mul' le_rfl ((gaussians a u (by linarith)).2.1 x)).trans ?_)
    rw [← mul_assoc]; exact mul_le_mul' k le_rfl
  refine ENNReal.toReal_le_of_le_ofReal (by have := rho_pos a T; positivity) ?_
  rw [PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' x : ℤ, 10 * {x : ℤ | T < x.natAbs}.indicator (gauss a u) x := ENNReal.tsum_le_tsum fun x => by
          by_cases e : T < x.natAbs
          · simp only [Set.indicator_of_mem (show x ∈ {x : ℤ | T < x.natAbs} from e)]; exact r x
          · rw [Set.indicator_of_notMem (show x ∉ {x : ℤ | T < x.natAbs} from e)]; exact zero_le
    _ ≤ 10 * (2 * .ofReal (rho a T)) := by rw [ENNReal.tsum_mul_left]; gcongr; exact both_tails h0 hu T
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
/-- The rest from the table for the residue. -/
theorem step_rest {a : ℝ} (ha : 7 ≤ a) (ha' : a ≤ 10) (x : ℤ) :
    statDist (rest a ((x : ℝ) / 16)) (step (rest a) 190 x) ≤ 1 / 2 ^ 225 := by
  have h0 : a ≠ 0 := by linarith
  have e : rest a ((x : ℝ) / 16) = (rest a (((x % 16 : ℤ) : ℝ) / 16)).map (· + x / 16) := by
    rw [rest_map_add h0, frac_split]
  rw [e, step, PMF.monad_map_eq_map]
  refine (statDist_map _ _ _).trans ((statDist_tabled _ 190 256).trans ?_)
  have t := tail_rest' ha (frac_abs x) 190
  have r := rho_eighteen (a := a) (by linarith) (T := 190) (by push_cast; linarith)
  norm_num at t r ⊢
  linarith

/-! ## The last rounding -/
theorem added_le (j : ℕ) : added j ≤ 10.29 := by
  have g : ∑ i ∈ range j, (1 : ℝ) / 256 ^ i = ∑ i ∈ range j, ((1 : ℝ) / 256) ^ i := by simp [div_pow]
  have g2 := geom_sum_eq (show (1 : ℝ) / 256 ≠ 1 by norm_num) j
  have p : 0 ≤ ((1 : ℝ) / 256) ^ j := by positivity
  have b : (((1 : ℝ) / 256) ^ j - 1) / (1 / 256 - 1) ≤ 256 / 255 := by
    rw [div_le_iff_of_neg (by norm_num)]; nlinarith
  rw [added, g, g2]
  nlinarith
theorem inner_sq {a : ℝ} (ha : 7.5 ≤ a) : inner a ^ 2 = a ^ 2 - added 63 / 256 := by
  rw [inner, Real.sq_sqrt]; nlinarith [added_le 63]
theorem inner_ge {a : ℝ} (ha : 7.5 ≤ a) : 7 ≤ inner a := by
  rw [inner]; exact Real.le_sqrt_of_sq_le (by nlinarith [added_le 63])
theorem inner_le {a : ℝ} (ha : 7.5 ≤ a) : inner a ≤ a := by
  rw [inner]; exact Real.sqrt_le_iff.2 ⟨by linarith, by linarith [added_ge 62]⟩
/-- **The last rounding.** -/
theorem last_draw {a : ℝ} (ha : 7.5 ≤ a) (x : ℤ) :
    statDist (gauss a ((x : ℝ) / 2 ^ 256)) ((chain 63 x).bind fun y => gauss (inner a) ((y : ℝ) / 16)) ≤
      63 * (1 / 2 ^ 231 + mixErr) + mixErr := by
  set τ := √(added 63)
  have hτ : τ ^ 2 = added 63 := Real.sq_sqrt (by linarith [added_ge 62])
  have τ3 : 3.2 ≤ τ := Real.le_sqrt_of_sq_le (added_ge 62)
  have τ4 : τ ≤ 3.21 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [added_le 63]⟩
  have i7 := inner_ge ha
  have isq := inner_sq ha
  have hc2 : a ^ 2 = inner a ^ 2 + (1 / 16) ^ 2 * τ ^ 2 := by rw [isq, hτ]; ring
  set w := inner a * τ / a
  have hw : w * a = inner a * τ := by simp only [w]; field_simp
  have w3 : 3 ≤ w := by
    simp only [w]; rw [le_div_iff₀ (by linarith)]
    have : 9 * a ^ 2 ≤ (inner a * τ) ^ 2 := by rw [mul_pow, isq, hτ]; nlinarith [added_ge 62, added_le 63]
    nlinarith [mul_pos (show 0 < inner a by linarith) (show 0 < τ by linarith)]
  have mix := mix_statDist (v := (x : ℝ) / 16 ^ 63) (by linarith) (by linarith) (by linarith) hc2 hw (by linarith) (by linarith)
    (by linarith) w3
  have e1 : (1 / 16 : ℝ) * ((x : ℝ) / 16 ^ 63) = (x : ℝ) / 2 ^ 256 := by
    rw [show (2 : ℝ) ^ 256 = 16 ^ 64 by norm_num]; field_simp
  have e2 : ∀ y : ℤ, gauss (inner a) ((1 / 16 : ℝ) * y) = gauss (inner a) ((y : ℝ) / 16) := fun y => by rw [one_div_mul_eq_div]
  rw [e1] at mix
  simp only [e2] at mix
  have c : statDist (chain (62 + 1) x) (gauss τ ((x : ℝ) / 16 ^ (62 + 1))) ≤ ((62 : ℕ) + 1) * (1 / 2 ^ 231 + mixErr) := chain_near 62 x
  have s := statDist_bind_left (chain 63 x) (gauss τ ((x : ℝ) / 16 ^ 63)) fun y => gauss (inner a) ((y : ℝ) / 16)
  have tr := statDist_triangle (gauss a ((x : ℝ) / 2 ^ 256)) ((gauss τ ((x : ℝ) / 16 ^ 63)).bind fun y => gauss (inner a) ((y : ℝ) / 16))
    ((chain 63 x).bind fun y => gauss (inner a) ((y : ℝ) / 16))
  have k1 := statDist_comm ((gauss τ ((x : ℝ) / 16 ^ 63)).bind fun y => gauss (inner a) ((y : ℝ) / 16))
    ((chain 63 x).bind fun y => gauss (inner a) ((y : ℝ) / 16))
  have k2 := statDist_comm (gauss τ ((x : ℝ) / 16 ^ 63)) (chain 63 x)
  push_cast at c
  have : (62 + 1 : ℝ) * (1 / 2 ^ 231 + mixErr) = 63 * (1 / 2 ^ 231 + mixErr) := by norm_num
  linarith

/-! ## The factor of the stock secret -/
theorem exp_1369 : exp (-13.69) ≤ 1.14 / 10 ^ 6 := by
  have h1 : (2.7182818283 : ℝ) ^ 13 ≤ exp 13 := by
    rw [show (13 : ℝ) = (13 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
  have h2 := Real.sum_le_exp_of_nonneg (x := 0.69) (by norm_num) 6
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h2
  have h3 : exp 13.69 = exp 13 * exp 0.69 := by rw [← exp_add]; norm_num
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), h3]
  refine le_trans ?_ (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)
  norm_num
theorem exp_24 : exp (-24) ≤ 4 / 10 ^ 11 := by
  have h1 : (2.7182818283 : ℝ) ^ 24 ≤ exp 24 := by
    rw [show (24 : ℝ) = (24 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  refine le_trans ?_ h1
  norm_num
theorem slack_inner : exp (1280 * slack (inner 10) + 1536 * slack (inner 7.5)) ≤ 1.0036 := by
  have hp := Gauss.pi_sq_gt
  have a1 : (99.95 : ℝ) ≤ inner 10 ^ 2 := by rw [inner_sq (by norm_num)]; nlinarith [added_le 63]
  have a2 : (56.2 : ℝ) ≤ inner 7.5 ^ 2 := by rw [inner_sq (by norm_num)]; nlinarith [added_le 63]
  have s1 := slack_le_mul (a := inner 10) (by nlinarith [inner_ge (show (7.5 : ℝ) ≤ 10 by norm_num)])
  have s2 := slack_le_mul (a := inner 7.5) (by nlinarith [inner_ge (show (7.5 : ℝ) ≤ 7.5 by norm_num)])
  have e1 : exp (-2 * π ^ 2 * inner 10 ^ 2 / 81) ≤ exp (-24) := exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; nlinarith)
  have e2 : exp (-2 * π ^ 2 * inner 7.5 ^ 2 / 81) ≤ exp (-13.69) := exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; nlinarith)
  have x0 : 0 ≤ 1280 * slack (inner 10) + 1536 * slack (inner 7.5) := by
    have := slack_pos (inner 10); have := slack_pos (inner 7.5); positivity
  have x1 : 1280 * slack (inner 10) + 1536 * slack (inner 7.5) ≤ 0.00352 := by
    have := exp_24; have := exp_1369; nlinarith
  refine (exp_le_exp.2 x1).trans ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
end Cost.Short
