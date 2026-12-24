import Graupel.Proof.GammaMain
import Graupel.Statement.IdealKeygen.Game
open Common.Gauss Common.Hop.Key Graupel.Rejection
/-! # The rounding error of Γ at the cut 28

The law of the rounding error, cut at distance 28, lies within the factor 2 ^ 0.0001 of the Gaussian on the grid, for each
weight with small curvature. The proof is that for the cut 27, with a window of 15 around the peak in place of 16. -/
noncomputable section
namespace Graupel.IdealKeygen.Cut
open Classical Real Function Common Graupel.Proof.Gamma
open scoped ENNReal
variable {f : ℝ → ℝ} {m c G t₀ H ε s T : ℝ}

/-- An integer of width 2 at a, within 28 of a. -/
def round28 (a : ℝ) : PMF ℤ := given (gauss 2 a) fun z => |z - a| ≤ 28
def off (a : ℝ) : PMF ℝ := (round28 a).map fun z : ℤ => z - a
theorem exp_small : exp (-21) ≤ 1 / 2 ^ 30 := by
  have : (2 : ℝ) ^ 30 ≤ exp 21 := by
    rw [show (21 : ℝ) = (21 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (a := 2.7) (by norm_num) (by linarith [exp_one_gt_d9]) 21)
  rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) this
theorem inner_ge (hs : 1 ≤ s) (hT : 7.5 * s ≤ T) (u : ℝ) : s * √(2 * π) * (1 - 1 / 2 ^ 26) ≤ inner s u T := by
  have s0 : 0 < s := by linarith
  have s2 : 0 < 2 * s := by linarith
  have term (x : ℤ) : rho s (x - u) ≤ kept s u T x + 1 / 2 ^ 30 * rho (2 * s) (x - u) := by
    unfold kept; split_ifs with h
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (rho_pos ..).le)
    · have far : (7.5 * s) ^ 2 ≤ ((x : ℝ) - u) ^ 2 := sq_abs ((x : ℝ) - u) ▸ pow_le_pow_left₀ (by positivity) (by linarith) 2
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right exp_small (rho_pos ..).le).trans_eq (zero_add _).symm)
      rw [rho, rho, ← exp_add, exp_le_exp, show -21 + -((x : ℝ) - u) ^ 2 / (2 * (2 * s) ^ 2) =
        -((x : ℝ) - u) ^ 2 / (2 * s ^ 2) + 3 * ((x - u) ^ 2 - 56 * s ^ 2) / (8 * s ^ 2) by field_simp; ring]
      exact le_add_of_nonneg_right (div_nonneg (by nlinarith [sq_nonneg s]) (by positivity))
  have sum := (summable_rho s0 u).tsum_le_tsum term ((summable_kept s0).add ((summable_rho s2 u).mul_left _))
  rw [(summable_kept s0).tsum_add ((summable_rho s2 u).mul_left _), tsum_mul_left] at sum
  have lo := theta_ge hs u
  have hi := theta_le (s := 2 * s) (by linarith) u
  have p : 0 ≤ s * √(2 * π) := by positivity
  change theta s u ≤ inner s u T + 1 / 2 ^ 30 * theta (2 * s) u at sum
  rw [mul_assoc 2 s] at hi
  linarith
theorem cut_apply (a : ℝ) (z : ℤ) : round28 a z = .ofReal (kept 2 a 28 z / inner 2 a 28) := by
  have t := theta_pos two_pos a
  have i := inner_pos (s := 2) (T := 28) (by norm_num) (by norm_num) a
  have e (x : ℤ) : {z : ℤ | |z - a| ≤ 28}.indicator (gauss 2 a) x = .ofReal (kept 2 a 28 x) * .ofReal (theta 2 a)⁻¹ := by
    by_cases h : |x - a| ≤ 28
    · rw [Set.indicator_of_mem (show x ∈ {z : ℤ | |z - a| ≤ 28} from h), kept, if_pos h, gauss_apply two_ne_zero,
        div_eq_mul_inv, ENNReal.ofReal_mul (rho_pos ..).le]
    · rw [Set.indicator_of_notMem (show x ∉ {z : ℤ | |z - a| ≤ 28} from h), kept, if_neg h]; simp
  have some : ∃ x ∈ {z : ℤ | |z - a| ≤ 28}, x ∈ (gauss 2 a).support := ⟨round a,
    (abs_sub_comm _ _).trans_le ((abs_sub_round a).trans (by norm_num)), by
      rw [PMF.mem_support_iff, gauss_apply two_ne_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos (rho_pos ..) t⟩
  rw [round28, given, dif_pos some, PMF.filter_apply]
  simp only [e]
  rw [ENNReal.tsum_mul_right, tsum_kept two_pos, ← ENNReal.ofReal_mul (kept_nonneg _), ← ENNReal.ofReal_mul i.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (kept_nonneg _) (by positivity))]
  congr 1; field_simp
theorem cut_meets {a : ℝ} {z : ℤ} (h : z ∈ (round28 a).support) : |z - a| ≤ 28 := by
  by_contra far
  rw [PMF.mem_support_iff, cut_apply, kept, if_neg far] at h
  simp at h

/-! ## One entry -/
theorem peak (h : Between f H ε) (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n) : ∃ (z₀ : ℤ) (G G' m : ℝ), |(z₀ : ℝ) / n| ≤ 28 ∧
    1 / 8 ≤ m ∧ m ≤ 1 / 8 + H ∧ |G'| ≤ (m + ε) / n ∧
    (∀ t, |t| ≤ 28 → rho 2 t * f t ≤
      rho 2 (z₀ / n) * f (z₀ / n) * exp (G' * (t - z₀ / n) - (m - ε) * (t - z₀ / n) ^ 2)) ∧
    ∀ t, |t| ≤ 43 → rho 2 (z₀ / n) * f (z₀ / n) * exp (G * (t - z₀ / n) - (m + ε) * (t - z₀ / n) ^ 2) ≤ rho 2 t * f t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have inside {z : ℤ} (lo : -(28 * (n : ℤ)) ≤ z) (hi : z ≤ 28 * n) : |(z : ℝ) / n| ≤ 28 := by
    rw [abs_div, abs_of_pos n0, div_le_iff₀ n0, abs_le]
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  obtain ⟨z₀, hz, best⟩ := (Finset.Icc (-(28 * (n : ℤ))) (28 * n)).exists_max_image (fun z => rho 2 (z / n) * f (z / n))
    ⟨0, by simp⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.1 hz
  have h₀ := inside lo hi
  obtain ⟨G, m, m0, m1, hm⟩ := h.weighted (h₀.trans (by norm_num))
  have p : 0 ≤ rho 2 (z₀ / n) * f (z₀ / n) := mul_nonneg (rho_pos ..).le (h _ (h₀.trans (by norm_num))).1
  have μ : 0 ≤ (m + ε) / n := by positivity
  suffices ∃ G', |G'| ≤ (m + ε) / n ∧ ∀ t, |t| ≤ 28 → rho 2 t * f t ≤
      rho 2 (z₀ / n) * f (z₀ / n) * exp (G' * (t - z₀ / n) - (m - ε) * (t - z₀ / n) ^ 2) by
    obtain ⟨G', a, b⟩ := this
    exact ⟨z₀, G, G', m, h₀, m0, m1, a, b, fun t ht => (hm t ht).1⟩
  rcases p.eq_or_lt with zero | pos
  · exact ⟨0, by simpa using μ, fun t ht => (hm t (ht.trans (by norm_num))).2.trans_eq (by rw [← zero, zero_mul, zero_mul])⟩
  have step (d : ℤ) (d2 : (d : ℝ) ^ 2 = 1) (lo : -(28 * (n : ℤ)) ≤ z₀ + d) (hi : z₀ + d ≤ 28 * n) : G * d ≤ (m + ε) / n := by
    have := (hm _ ((inside lo hi).trans (by norm_num))).1.trans (best _ (Finset.mem_Icc.2 ⟨lo, hi⟩))
    rw [mul_le_iff_le_one_right pos, exp_le_one_iff, show (((z₀ + d : ℤ) : ℝ) / n - z₀ / n) = d / n by push_cast; ring,
      div_pow, d2, show G * (d / n) - (m + ε) * (1 / n ^ 2) = (G * d - (m + ε) / n) / n by field_simp,
      div_le_iff₀ n0] at this
    linarith
  have swap (G' : ℝ) (hG : ∀ t, |t| ≤ 28 → G * (t - z₀ / n) ≤ G' * (t - z₀ / n)) : ∀ t, |t| ≤ 28 → rho 2 t * f t ≤
      rho 2 (z₀ / n) * f (z₀ / n) * exp (G' * (t - z₀ / n) - (m - ε) * (t - z₀ / n) ^ 2) := fun t ht =>
    (hm t (ht.trans (by norm_num))).2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [hG t ht])) p)
  by_cases up : G ≤ (m + ε) / n
  · by_cases down : -((m + ε) / n) ≤ G
    · exact ⟨G, abs_le.2 ⟨down, up⟩, swap G fun _ _ => le_rfl⟩
    · have e : z₀ = -(28 * n) := by
        by_contra ne
        have := step (-1) (by norm_num) (by omega) (by omega)
        push_cast at this; exact down (by linarith)
      have e' : (z₀ : ℝ) / n = -28 := by rw [e]; push_cast; field_simp
      refine ⟨-((m + ε) / n), by rw [abs_neg, abs_of_nonneg μ], swap _ fun t ht => ?_⟩
      exact mul_le_mul_of_nonneg_right (not_le.1 down).le (by linarith [(abs_le.1 ht).1])
  · have e : z₀ = 28 * n := by
      by_contra ne
      have := step 1 (by norm_num) (by omega) (by omega)
      push_cast at this; exact up (by linarith)
    have e' : (z₀ : ℝ) / n = 28 := by rw [e]; push_cast; field_simp
    refine ⟨(m + ε) / n, by rw [abs_of_nonneg μ], swap _ fun t ht => ?_⟩
    exact mul_le_mul_of_nonpos_right (not_le.1 up).le (by linarith [(abs_le.1 ht).2])
theorem above (a : ℝ) (hm : 0 < m) (h2 : m ≤ 1 / 2) (hc : 0 ≤ c)
    (hf : ∀ t, |t| ≤ 28 → rho 2 t * f t ≤ c * exp (G * (t - t₀) - m * (t - t₀) ^ 2)) :
    avg (off a) (fun t => .ofReal (f t)) ≤
      .ofReal (c * (exp (G ^ 2 / (4 * m)) * (dev m * (1 + 1 / 2 ^ 27)) / (2 * (1 - 1 / 2 ^ 26)))) := by
  have i := inner_ge (s := 2) (T := 28) (by norm_num) (by norm_num) a
  have i0 := inner_pos (s := 2) (T := 28) (by norm_num) (by norm_num) a
  have d := one_le_dev hm h2
  have k : 0 ≤ c * exp (G ^ 2 / (4 * m)) / inner 2 a 28 := by positivity
  have term (z : ℤ) : round28 a z * .ofReal (f (z - a)) ≤ .ofReal (c * exp (G ^ 2 / (4 * m)) / inner 2 a 28) *
      .ofReal (rho (dev m) (z - (a + t₀ + G / (2 * m)))) := by
    rw [cut_apply, ← ENNReal.ofReal_mul (div_nonneg (kept_nonneg _) i0.le), ← ENNReal.ofReal_mul k, kept]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ((hf _ h).trans_eq ?_) i0.le
      rw [rho_dev hm, mul_assoc, ← exp_add]; congr 2; field_simp; ring
    · rw [zero_div, zero_mul]; exact mul_nonneg k (rho_pos ..).le
  rw [off, avg_map]
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_rho (by linarith), ← ENNReal.ofReal_mul k]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) i)
    (theta_le d _) (theta_pos (by linarith) _).le (by positivity)).trans_eq ?_)
  field_simp
theorem below {bits : ℕ} {z₀ : ℤ} (h₀ : |(z₀ : ℝ) / 2 ^ bits| ≤ 28) (h8 : 1 / 8 ≤ m) (h2 : m ≤ 1 / 2) (hc : 0 ≤ c)
    (hf : ∀ t, |t| ≤ 43 → c * exp (G * (t - z₀ / 2 ^ bits) - m * (t - z₀ / 2 ^ bits) ^ 2) ≤ rho 2 t * f t) :
    .ofReal (c * (dev m * (1 - 1 / 2 ^ 26) / (2 * (1 + 1 / 2 ^ 27)))) ≤
      avg (grid bits) fun t => if |t| ≤ 43 then .ofReal (f t) else 0 := by
  have hm : 0 < m := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ bits := ⟨_, rfl⟩
  have D1 : 1 ≤ D := hD ▸ one_le_pow₀ one_le_two
  have D0 : 0 < D := by linarith
  have d := one_le_dev hm h2
  have d2 : dev m ≤ 2 := sqrt_le_iff.2 ⟨zero_le_two, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  have θ := theta_pos (s := 2 * D) (by positivity) 0
  rw [grid, avg_map]
  rw [← hD] at h₀ hf ⊢
  obtain ⟨A, hA⟩ : ∃ A : ℤ → ℝ≥0∞, A = fun z => gauss (2 * D) 0 z * if |(z : ℝ) / D| ≤ 43 then .ofReal (f (z / D)) else 0 := ⟨_, rfl⟩
  have one (j : ℤ) (hj : |(j : ℝ)| ≤ 15 * D) :
      .ofReal (c / theta (2 * D) 0 * exp (G * (j / D)) * rho (dev m * D) (j - 0)) ≤ A (z₀ + j) := by
    have e : ((z₀ + j : ℤ) : ℝ) / D = z₀ / D + j / D := by push_cast; ring
    have near : |((z₀ + j : ℤ) : ℝ) / D| ≤ 43 := by
      have : |(j : ℝ) / D| ≤ 15 := by rw [abs_div, abs_of_pos D0, div_le_iff₀ D0]; exact hj
      rw [e]; exact (abs_add_le ..).trans (by linarith)
    have r (s x : ℝ) : rho (s * D) (x - 0) = rho s (x / D) := by rw [rho, rho]; congr 1; field_simp; ring
    rw [hA]
    simp only [if_pos near]
    rw [gauss_apply (by positivity), ← ENNReal.ofReal_mul (div_nonneg (rho_pos ..).le θ.le), r, r, div_mul_eq_mul_div (rho _ _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hf _ near) θ.le))
    rw [e, add_sub_cancel_left, rho_dev hm, sub_eq_add_neg, exp_add]; ring
  have pair (j : ℤ) : 2 * (.ofReal (c / theta (2 * D) 0) * .ofReal (kept (dev m * D) 0 (15 * D) j)) ≤ A (z₀ + j) + A (z₀ - j) := by
    unfold kept; split_ifs with hj
    · rw [sub_zero] at hj
      refine le_trans ?_ (add_le_add (one j hj) (one (-j) (by simpa using hj)))
      have ρ := rho_pos (dev m * D) (j - 0)
      have e : rho (dev m * D) (((-j : ℤ) : ℝ) - 0) = rho (dev m * D) (j - 0) := by simp [rho]
      rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul zero_le_two]
      have : 2 ≤ exp (G * (j / D)) + exp (G * (((-j : ℤ) : ℝ) / D)) := by
        have := add_one_le_exp (G * (j / D)); have := add_one_le_exp (G * (((-j : ℤ) : ℝ) / D))
        have : G * (((-j : ℤ) : ℝ) / D) = -(G * (j / D)) := by push_cast; ring
        linarith
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ c / theta (2 * D) 0 * rho (dev m * D) (j - 0) by positivity)])
    · simp
  have sum := ENNReal.tsum_le_tsum pair
  rw [ENNReal.tsum_add, show ∑' j, A (z₀ + j) = _ from (Equiv.addLeft z₀).tsum_eq A,
    show ∑' j, A (z₀ - j) = _ from (Equiv.subLeft z₀).tsum_eq A, ← two_mul, ENNReal.tsum_mul_left,
    ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, ENNReal.tsum_mul_left, tsum_kept (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at sum
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (sum.trans_eq (by rw [hA]; rfl))
  refine le_trans (le_of_eq ?_) (mul_le_mul (div_le_div_of_nonneg_left hc θ (theta_le (by linarith) 0))
    (inner_ge (by nlinarith) (by nlinarith) 0) (by positivity) (by positivity))
  field_simp
theorem line {bits : ℕ} (h : Between f 0.13 1.7e-8) (hb : 11 ≤ bits) (a : ℝ) : avg (off a) (fun t => .ofReal (f t)) ≤
    .ofReal (1 + 5e-7) * avg (grid bits) fun t => if |t| ≤ 43 then .ofReal (f t) else 0 := by
  obtain ⟨z₀, G, G', m, h₀, m0, m1, slope, up, down⟩ := peak h (by norm_num) (n := 2 ^ bits) (by positivity)
  push_cast at h₀ slope up down
  have c0 := mul_nonneg (rho_pos 2 (z₀ / 2 ^ bits)).le (h _ (h₀.trans (by norm_num))).1
  refine (above a (by linarith) (by linarith) c0 up).trans (le_trans ?_
    (mul_le_mul_right (below h₀ (by linarith) (by linarith) c0 down) _))
  rw [← ENNReal.ofReal_mul (by norm_num), mul_left_comm (1 + 5e-7)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c0)
  have D : (2048 : ℝ) ≤ 2 ^ bits := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hb)
  have g : |G'| ≤ 0.26 / 2048 := slope.trans (div_le_div₀ (by norm_num) (by linarith) (by norm_num) D)
  have y : G' ^ 2 / (4 * (m - 1.7e-8)) ≤ 3.3e-8 := by
    have := sq_abs G' ▸ pow_le_pow_left₀ (abs_nonneg _) g 2
    rw [div_le_iff₀ (by linarith)]; linarith
  have y0 : 0 ≤ G' ^ 2 / (4 * (m - 1.7e-8)) := div_nonneg (sq_nonneg _) (by linarith)
  have e : exp (G' ^ 2 / (4 * (m - 1.7e-8))) ≤ 1 + 6.6e-8 := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := G' ^ 2 / (4 * (m - 1.7e-8))) (by rw [abs_of_nonneg y0]; linarith))).2
    rw [abs_of_nonneg y0] at this; linarith
  have s : dev (m - 1.7e-8) ≤ (1 + 1.5e-7) * dev (m + 1.7e-8) := by
    refine sqrt_le_iff.2 ⟨by unfold dev; positivity, ?_⟩
    rw [mul_pow, dev, sq_sqrt (by positivity), mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have d0 : 0 ≤ dev (m + 1.7e-8) := sqrt_nonneg _
  have := mul_le_mul e s (sqrt_nonneg _) (by norm_num)
  rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith

/-! ## All entries -/
theorem off_inside {a t : ℝ} (h : t ∈ (off a).support) : |t| ≤ 28 := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact cut_meets hz
theorem ratio {w} (h : Curved 0.13 1.7e-8 w) {bits : ℕ} (hb : 11 ≤ bits) (a : Fin 128 → ℝ) :
    avg ((each 128 fun k => round28 (a k)).map fun γ k => γ k - a k) w ≤ .ofReal (2 ^ (0.0001 : ℝ)) * avg (gridGaussian bits) w := by
  obtain ⟨f, hf⟩ := h
  rw [show avg _ w = avg (each 128 fun k => off (a k)) w from
    (avg_map ..).trans (avg_each_map (fun k => round28 (a k)) (fun k z => (z : ℝ) - a k) w), normal_eq]
  refine (places (In := fun t : ℝ => |t| ≤ 43) (a₀ := 0) (by norm_num) (grid bits) (.ofReal (1 + 5e-7)) _ w
    (fun k t ht => (off_inside ht).trans (by norm_num)) fun y hy k => ?_).trans (mul_le_mul' ?_ (avg_mono _ fun y => ?_))
  · refine (avg_on fun t ht => (hf _ (Box.update hy k ((off_inside ht).trans (by norm_num)))).1.le).trans
      ((line ((hf y hy).2 k) hb _).trans (mul_le_mul_right (avg_mono _ fun t => ?_) _))
    split_ifs with ht
    exacts [(hf _ (Box.update hy k ht)).1.ge, le_rfl]
  · rw [← ENNReal.ofReal_pow (by norm_num), Real.rpow_def_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by norm_num)
      ((add_comm ..).trans_le (Real.add_one_le_exp 5e-7)) 128).trans ?_)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := Real.log_two_gt_d9
    push_cast; linarith
  · split_ifs
    exacts [le_rfl, zero_le]
end Graupel.IdealKeygen.Cut
