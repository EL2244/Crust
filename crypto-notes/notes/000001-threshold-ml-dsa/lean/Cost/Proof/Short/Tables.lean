import Cost.Proof.Short.Sampler
import Cost.Proof.Noise.Tail
import Common.Tools.GaussConv
/-! # Tables, tails and sums at fixed widths -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Gauss Finset Real
open Cost.Ladder (tail statDist_tabled both_tails)
open scoped ENNReal

theorem exp_162 : Real.exp (-162) ≤ 1 / 2 ^ 233 := by
  have h := Real.log_two_lt_d9
  rw [show (1 : ℝ) / 2 ^ 233 = Real.exp (-(233 * Real.log 2)) by
    rw [Real.exp_neg, show (233 : ℝ) = (233 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, one_div]]
  exact Real.exp_le_exp.2 (by nlinarith)
/-- Eighteen widths out, the density has fallen under `e^{-162}`. -/
theorem rho_eighteen {a : ℝ} (ha : 0 < a) {T : ℕ} (hT : 18 * a ≤ T) : rho a T ≤ 1 / 2 ^ 233 := by
  refine le_trans ?_ exp_162
  rw [rho]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ (by positivity)]
  have : (18 * a) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  nlinarith
theorem tail_gauss {a u : ℝ} (ha : 0 < a) (hu : |u| ≤ 1) {T : ℕ} (hT : 18 * a ≤ T) : tail (gauss a u) T ≤ 2 / 2 ^ 233 := by
  have h := both_tails ha.ne' hu T
  unfold tail
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ?_)
  rw [show (2 : ℝ) / 2 ^ 233 = 2 * (1 / 2 ^ 233) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (rho_eighteen ha hT))
/-- A table at 256 bits, eighteen widths out. -/
theorem tab_gauss {a u : ℝ} (ha : 0 < a) (hu : |u| ≤ 1) {T : ℕ} (hT : 18 * a ≤ T) (hT' : T ≤ 2 ^ 16) :
    statDist (gauss a u) (tab (gauss a u) T) ≤ 1 / 2 ^ 231 := by
  refine (statDist_tabled (gauss a u) T 256).trans ?_
  have := tail_gauss ha hu hT
  have : (2 * T : ℝ) / 2 ^ 256 ≤ 2 ^ 17 / 2 ^ 256 := by gcongr; exact_mod_cast (by omega : 2 * T ≤ 2 ^ 17)
  norm_num at *
  linarith

/-! ## A ratio bounds the distance -/
theorem excess_of_ratio {β : Type} {p q : PMF β} {k : ℝ≥0∞} (h : RatioLe k p q) : excess p q ≤ k - 1 := by
  rw [excess]
  calc ∑' x, (p x - q x) ≤ ∑' x, (k - 1) * q x := ENNReal.tsum_le_tsum fun x => by
        rw [ENNReal.sub_mul (fun _ _ => (q.apply_ne_top x)), one_mul]; exact tsub_le_tsub_right (h x) _
    _ = k - 1 := by rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
theorem statDist_of_ratio {β : Type} {p q : PMF β} {r : ℝ} (hr : 1 ≤ r) (h : RatioLe (.ofReal r) p q) : statDist p q ≤ r - 1 := by
  rw [statDist_eq_excess]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ((excess_of_ratio h).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
theorem delta_small : (1 + delta 3) / (1 - delta 3) - 1 ≤ 1 / 2 ^ 253 := by
  have h := delta_three_le
  have h0 := delta_nonneg 3
  have e : (2 : ℝ) ^ (-(255.2 : ℝ)) ≤ 1 / 2 ^ 255 := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have d : delta 3 ≤ 1 / 2 ^ 255 := h.trans e
  have q : 0 < 1 - delta 3 := by have : (1 : ℝ) / 2 ^ 255 < 1 := by norm_num
                                 linarith
  rw [div_sub_one q.ne', div_le_div_iff₀ q (by norm_num)]
  nlinarith

/-! ## Wide draws -/
/-- `x + 64 x'` for exact Gaussians of widths 200 and `√(y² - 200²)/64` is near the Gaussian of width `y`. -/
theorem wide_exact {y : ℝ} (hy : 800 ≤ y) :
    statDist (gauss y) (conv (gauss 200) ((gauss (√(y ^ 2 - 200 ^ 2) / 64)).map (64 * ·))) ≤ 1 / 2 ^ 253 := by
  have b0 : 0 < √(y ^ 2 - 200 ^ 2) / 64 := div_pos (Real.sqrt_pos.2 (by nlinarith)) (by norm_num)
  have h2 : y ^ 2 = 200 ^ 2 + ((64 : ℤ) : ℝ) ^ 2 * (√(y ^ 2 - 200 ^ 2) / 64) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  have hw : 3 * y ≤ 200 * (√(y ^ 2 - 200 ^ 2) / 64) := by
    have s : 0.96 * y ≤ √(y ^ 2 - 200 ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have := (conv_gauss_scaled (by norm_num) b0 (by linarith) 64 h2 (by norm_num) hw 0 0).2
  simp only [mul_zero, add_zero] at this
  have d := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num)
  have r1 : 1 ≤ (1 + delta 3) / (1 - delta 3) := by
    rw [le_div_iff₀ (by linarith)]; linarith [delta_nonneg 3]
  refine (statDist_of_ratio r1 ?_).trans delta_small
  convert this using 2
theorem wide_near {y : ℝ} (hy : 800 ≤ y) (hy' : y ≤ 2 ^ 14) : statDist (gauss y) (wide y) ≤ 1 / 2 ^ 229 := by
  have b0 : 0 < √(y ^ 2 - 200 ^ 2) / 64 := div_pos (Real.sqrt_pos.2 (by nlinarith)) (by norm_num)
  have bb : 18 * (√(y ^ 2 - 200 ^ 2) / 64) ≤ ((4608 : ℕ) : ℝ) := by
    have : √(y ^ 2 - 200 ^ 2) ≤ y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h : √(y ^ 2 - 200 ^ 2) ≤ 16384 := this.trans (by norm_num at hy'; exact hy')
    have h' : √(y ^ 2 - 200 ^ 2) / 64 ≤ 256 := by rw [div_le_iff₀ (by norm_num)]; linarith
    push_cast; linarith
  have e : wide y = conv (tab (gauss 200) 3600) ((tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608).map (64 * ·)) := by
    show (tab (gauss 200) 3600).bind (fun x => (tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608).bind fun x' => PMF.pure (x + 64 * x')) =
      (tab (gauss 200) 3600).bind fun a => ((tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608).map (64 * ·)).bind fun b => PMF.pure (a + b)
    congr 1; funext a; rw [PMF.bind_map]; rfl
  rw [e]
  have t1 := wide_exact hy
  have t2 := tab_gauss (a := 200) (u := 0) (T := 3600) (by norm_num) (by simp) (by norm_num) (by norm_num)
  have t3 := tab_gauss (a := √(y ^ 2 - 200 ^ 2) / 64) (u := 0) (T := 4608) b0 (by simp) bb (by norm_num)
  have t4 := statDist_conv (gauss 200) (tab (gauss 200) 3600) ((gauss (√(y ^ 2 - 200 ^ 2) / 64)).map (64 * ·))
    ((tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608).map (64 * ·))
  have t5 := statDist_map (gauss (√(y ^ 2 - 200 ^ 2) / 64)) (tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608) (64 * ·)
  have t6 := statDist_triangle (gauss y) (conv (gauss 200) ((gauss (√(y ^ 2 - 200 ^ 2) / 64)).map (64 * ·)))
    (conv (tab (gauss 200) 3600) ((tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608).map (64 * ·)))
  have : (1 : ℝ) / 2 ^ 253 + (1 / 2 ^ 231 + 1 / 2 ^ 231) ≤ 1 / 2 ^ 229 := by norm_num
  linarith
end Cost.Short
