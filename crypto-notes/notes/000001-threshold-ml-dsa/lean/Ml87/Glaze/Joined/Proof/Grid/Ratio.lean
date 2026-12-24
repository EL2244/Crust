import Ml87.Glaze.Joined.Proof.Grid.Base
/-! # A lower bound on the ratio, and the divergence of one coefficient -/
noncomputable section
namespace Glaze.Game.Grid.Narrow
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (rho_sqrt tsum_rho join)
open Finset (univ range)
open scoped ENNReal
variable {ι : Type} [Fintype ι] {p : ℝ} {V : ι → ℝ} {v g : ℝ}

theorem fall_tiny {W t : ℝ} (h : 0.95 ≤ W * t ^ 2) : 3 * fall W t ≤ 3 / 10 ^ 8 := by
  have : fall W t ≤ 2⁻¹ ^ 27 := exp_le_half_pow 27 (by push_cast; nlinarith [pi_sq_gt])
  linarith
theorem cos_add_le (x φ : ℝ) : cos (x + φ) ≤ cos x - φ * sin x + 3 * φ ^ 2 := by
  have c := abs_le.1 (abs_cos_le_one x); have s := abs_le.1 (abs_sin_le_one x)
  rcases le_total 1 |φ| with big | small
  · have : φ * sin x ≤ |φ| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one x))
    nlinarith [cos_le_one (x + φ), sq_abs φ]
  · have near (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 1) : |sin y - y| ≤ y ^ 2 := by
      rcases y0.eq_or_lt with rfl | y0
      · simp
      · rw [abs_le]; constructor <;> nlinarith [sin_gt_sub_cube y0, sin_le y0.le, mul_pos y0 y0, mul_le_mul_of_nonneg_left y1 (mul_pos y0 y0).le]
    have d : |sin φ - φ| ≤ φ ^ 2 := by
      rcases le_total 0 φ with q | q
      · exact near φ q (by rwa [abs_of_nonneg q] at small)
      · have := near (-φ) (by linarith) (by rwa [abs_of_nonpos q] at small)
        rwa [sin_neg, neg_sq, show -sin φ - -φ = -(sin φ - φ) by ring, abs_neg] at this
    have e : |sin x * (sin φ - φ)| ≤ φ ^ 2 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one x)).trans d
    have f := one_sub_sq_div_two_le_cos (x := φ)
    rw [cos_add]
    nlinarith [(abs_le.1 e).1, mul_nonneg (sub_nonneg.2 (cos_le_one φ)) (show 0 ≤ 1 + cos x by linarith), cos_le_one φ, sq_nonneg φ]
/-- The first wave of the sum of all weights, after the sum over the grid. -/
abbrev damped (p : ℝ) (V : ι → ℝ) (v g : ℝ) : ℝ := height p V v g 1 * fall ((v - g) * g / v) 1
/-- The sum over the grid, from below, by the tangent to the inverse. -/
theorem grid_ge (h : Facts p V v g) {η W : ℝ} (hε : ∑ k ∈ range 128, height p V v g (k + 1) ≤ 1 / 20) (hη : ∑ k ∈ range 127, height p V v g (k + 2) ≤ η) (η1 : η ≤ 1 / 20)
    (hW : 1 ≤ W) (κ : fall W (1 / 64) = fall ((v - g) * g / v) 1) (μ : ℝ) :
    (1 - 6 / 10 ^ 8) / (1 + damped p V v g * cos (2 * π * (μ / 64)) + (η + 1 / 10 ^ 7)) ≤ (∑' e : ℤ, rho √W (e - μ) / level p V v g e) / (√W * √(2 * π)) := by
  have W0 : 0 < W := by linarith
  have n0 : 0 < √W * √(2 * π) := by positivity
  have h0 := height_nonneg (p := p) (V := V) (v := v) (g := g) 1
  have η0 : 0 ≤ η := (Finset.sum_nonneg fun k _ => height_nonneg _).trans hη
  have h1 : height p V v g 1 ≤ 1 / 20 := le_trans (by
    have := Finset.single_le_sum (f := fun k : ℕ => height p V v g (k + 1)) (fun k _ => height_nonneg _) (Finset.mem_range.2 (show 0 < 128 by norm_num))
    simpa using this) hε
  have f1 : fall ((v - g) * g / v) 1 ≤ 1 := by rw [← κ]; exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have f0 := fall_pos ((v - g) * g / v) 1
  have lv (e : ℤ) : 1 / 2 ≤ level p V v g e := by linarith [(abs_le.1 (level_mem h hε e)).1]
  have up (e : ℤ) : level p V v g e ≤ 1 + η + 1 / 10 ^ 10 + height p V v g 1 * cos (2 * π * (1 / 64 * e + 0)) := by
    have a := (abs_le.1 (level_near h e)).2
    rw [Finset.sum_range_succ'] at a
    have b : ∑ k ∈ range 127, height p V v g ((k + 1 : ℕ) + 1) * cos (2 * π * (((k + 1 : ℕ) + 1) / 64 * e)) ≤ η := le_trans (Finset.sum_le_sum fun k _ => by
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = k + 2 by push_cast; ring]
      exact mul_le_of_le_one_right (height_nonneg _) (cos_le_one _)) hη
    simp only [Nat.cast_zero, zero_add, add_zero] at a ⊢
    linarith
  have s := summable_rho (sqrt_pos.2 W0) μ
  have sc : Summable fun e : ℤ => rho √W (e - μ) * cos (2 * π * (1 / 64 * e + 0)) := .of_norm_bounded s fun e => by
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (rho_pos _ _)]; exact mul_le_of_le_one_right (rho_pos _ _).le (abs_cos_le_one _)
  have sd : Summable fun e : ℤ => rho √W (e - μ) / level p V v g e :=
    .of_nonneg_of_le (fun e => div_nonneg (rho_pos _ _).le (by linarith [lv e])) (fun e => div_le_div_of_nonneg_left (rho_pos _ _).le (by norm_num) (lv e)) (s.div_const _)
  have N := abs_le.1 ((theta_near W0 0 (by push_cast; nlinarith [pi_sq_gt]) μ).trans (fall_tiny (by push_cast; linarith)))
  have C := (abs_le.1 ((wave_near (by linarith : 1 / 16 ≤ W) (t := 1 / 64) (by norm_num [abs_of_pos]) μ 0).trans
    (fall_tiny (by rw [abs_of_pos (by norm_num)]; linarith)))).2
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, theta] at N
  rw [κ, add_zero (1 / 64 * μ), one_div_mul_eq_div] at C
  have cb := abs_le.1 (abs_cos_le_one (2 * π * (μ / 64)))
  set m := 1 + damped p V v g * cos (2 * π * (μ / 64)) + (η + 1 / 10 ^ 7) with hm
  have d1 : damped p V v g ≤ 1 / 20 := (mul_le_of_le_one_right h0 f1).trans h1
  have m0 : 0 < m := by nlinarith [mul_nonneg h0 f0.le]
  have key := Summable.tsum_le_tsum (f := fun e : ℤ => (2 / m - (1 + η + 1 / 10 ^ 10) / m ^ 2) * rho √W (e - μ) -
      height p V v g 1 / m ^ 2 * (rho √W (e - μ) * cos (2 * π * (1 / 64 * e + 0)))) (g := fun e : ℤ => rho √W (e - μ) / level p V v g e) (fun e => by
    have l0 : 0 < level p V v g e := by linarith [lv e]
    have t : 2 / m - level p V v g e / m ^ 2 ≤ 1 / level p V v g e := by
      rw [div_sub_div _ _ m0.ne' (by positivity), div_le_div_iff₀ (by positivity) l0]
      nlinarith [mul_nonneg m0.le (sq_nonneg (m - level p V v g e))]
    have u := div_le_div_of_nonneg_right (up e) (sq_nonneg m)
    have := mul_le_mul_of_nonneg_right (show 2 / m - (1 + η + 1 / 10 ^ 10 + height p V v g 1 * cos (2 * π * (1 / 64 * e + 0))) / m ^ 2 ≤ 1 / level p V v g e by linarith)
      (rho_pos √W (e - μ)).le
    refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
    ring) ((s.mul_left _).sub (sc.mul_left _)) sd
  rw [(s.mul_left _).tsum_sub (sc.mul_left _), tsum_mul_left, tsum_mul_left] at key
  refine le_trans ?_ (div_le_div_of_nonneg_right key n0.le)
  rw [sub_div _ _ (√W * √(2 * π)), mul_div_assoc, mul_div_assoc]
  generalize (∑' e : ℤ, rho √W (e - μ)) / (√W * √(2 * π)) = A at N ⊢
  generalize (∑' e : ℤ, rho √W (e - μ) * cos (2 * π * (1 / 64 * e + 0))) / (√W * √(2 * π)) = B at C ⊢
  have t : (1 + η + 1 / 10 ^ 10) * A + height p V v g 1 * B ≤ m := by
    have := mul_le_mul_of_nonneg_left (show B ≤ fall ((v - g) * g / v) 1 * cos (2 * π * (μ / 64)) + 3 / 10 ^ 8 by linarith) h0
    rw [hm, damped]; nlinarith [N.2]
  have e : (2 / m - (1 + η + 1 / 10 ^ 10) / m ^ 2) * A - height p V v g 1 / m ^ 2 * B = (2 * A - ((1 + η + 1 / 10 ^ 10) * A + height p V v g 1 * B) / m) / m := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [(div_le_one m0).2 t, N.1]) m0.le
/-- The inverse of the ratio is at most an exponential, whose exponent has the waves of the centre in it. -/
theorem ratio_ge (h : Facts p V v g) {η ε : ℝ} (hε : ∑ k ∈ range 128, height p V v g (k + 1) ≤ 1 / 20) (hη : ∑ k ∈ range 127, height p V v g (k + 2) ≤ η) (η1 : η ≤ 1 / 20)
    (two : 3 * fall v 2 ≤ ε) (ε1 : ε ≤ 1 / 100) (c : ℝ) (s : ℤ) : let d := 1 + 2 * fall v 1 * cos (2 * π * c) - ε; let φ := 2 * π * (g / v) * (s - c)
    exp (-((-(2 * fall v 1 - damped p V v g) * cos (2 * π * c) - damped p V v g * (φ * sin (2 * π * c)) + damped p V v g * (3 * φ ^ 2) + (η + ε + 1 / 10 ^ 7)) / d +
      1 / 10 ^ 7)) ≤ ratio p V v g c s := by
  intro d φ
  obtain ⟨⟨g0, g1⟩, ⟨v0, v1⟩, -⟩ := id h
  have hg : 0 < g := by linarith
  have hv : 0 < v := by linarith
  have hL : 0 < 4096 * (v - g) := by linarith
  have hW : 1 ≤ 4096 * (v - g) * g / v := by rw [le_div_iff₀ hv]; nlinarith [mul_le_mul (show 0.99 * v ≤ v - g by linarith) g0 (by norm_num) (by linarith)]
  have M := grid_ge h hε hη η1 hW (by unfold fall; congr 1; ring) (64 * (v - g) * (s - c) / v)
  have F := (abs_le.1 ((theta_near hv 1 (by push_cast; nlinarith [pi_sq_gt]) c).trans (show _ ≤ ε by norm_num; exact two))).1
  have H := (abs_le.1 ((theta_near hL 0 (by push_cast; nlinarith [pi_sq_gt]) 0).trans (fall_tiny (by push_cast; linarith)))).2
  simp only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add, one_mul] at F H
  rw [show 2 * π * (64 * (v - g) * (s - c) / v / 64) = s * (2 * π) - (2 * π * c + φ) by simp only [φ]; field_simp; ring, cos_int_mul_two_pi_sub] at M
  have D1 : fall v 1 ≤ 1 / 40 := by
    have : fall v 1 ≤ exp (-3.9) := exp_le_exp.2 (by nlinarith [pi_sq_gt])
    have e := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3.9 by norm_num) 9
    rw [exp_neg] at this
    exact this.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) e))
  have D0 := fall_pos v 1
  have cb := abs_le.1 (abs_cos_le_one (2 * π * c))
  have d0 : 0.9 ≤ d := by simp only [d]; nlinarith
  have k0 : 0 ≤ damped p V v g := mul_nonneg (height_nonneg _) (fall_pos ..).le
  have η0 : 0 ≤ η := (Finset.sum_nonneg fun k _ => height_nonneg _).trans hη
  have tL := theta_pos (sqrt_pos.2 hL) 0
  have e : ratio p V v g c s = theta √v c / (√v * √(2 * π)) * ((∑' e : ℤ, rho √(4096 * (v - g) * g / v) (e - 64 * (v - g) * (s - c) / v) / level p V v g e) /
      (√(4096 * (v - g) * g / v) * √(2 * π))) / (theta √(4096 * (v - g)) 0 / (√(4096 * (v - g)) * √(2 * π))) := by
    rw [ratio, sqrt_div' _ hv.le, sqrt_mul hL.le]; field_simp
  have Hp : 0 < theta √(4096 * (v - g)) 0 / (√(4096 * (v - g)) * √(2 * π)) := by positivity
  rw [e]
  generalize theta √(4096 * (v - g)) 0 / _ = H' at H Hp ⊢
  generalize (∑' e : ℤ, rho _ _ / level p V v g e) / _ = M' at M ⊢
  generalize theta √v c / _ = F' at F ⊢
  set m := 1 + damped p V v g * cos (2 * π * c + φ) + (η + 1 / 10 ^ 7) with hm
  have turn := mul_le_mul_of_nonneg_left (cos_add_le (2 * π * c) φ) k0
  have vg : 0 < v - g := by linarith
  have k1 : damped p V v g ≤ 1 / 20 := by
    have a := Finset.single_le_sum (f := fun k : ℕ => height p V v g (k + 1)) (fun k _ => height_nonneg _) (Finset.mem_range.2 (show 0 < 128 by norm_num))
    have f1 : fall ((v - g) * g / v) 1 ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by have := vg; positivity))
    exact (mul_le_of_le_one_right (height_nonneg _) f1).trans (le_trans (by simpa using a) hε)
  have m0 : 0 < m := by nlinarith [neg_one_le_cos (2 * π * c + φ)]
  have dp : 0 < d := by linarith
  have one : exp (-((m - d) / d)) ≤ d / m := by
    rw [exp_neg, ← inv_div m]
    exact inv_anti₀ (by positivity) (le_trans (by rw [sub_div, div_self dp.ne']; linarith) (add_one_le_exp _))
  have two' : exp (-(1 / 10 ^ 7)) ≤ (1 - 6 / 10 ^ 8) / (1 + 3 / 10 ^ 8) := by
    rw [exp_neg]
    exact (inv_anti₀ (by norm_num) (add_one_le_exp _)).trans (by norm_num)
  calc _ ≤ exp (-((m - d) / d)) * exp (-(1 / 10 ^ 7)) := by
        rw [← exp_add, ← neg_add]
        exact exp_le_exp.2 (neg_le_neg (add_le_add_left (div_le_div_of_nonneg_right (by simp only [hm, d]; linarith) dp.le) _))
    _ ≤ d / m * ((1 - 6 / 10 ^ 8) / (1 + 3 / 10 ^ 8)) := mul_le_mul one two' (exp_pos _).le (by positivity)
    _ = d * ((1 - 6 / 10 ^ 8) / m) / (1 + 3 / 10 ^ 8) := by ring
    _ ≤ _ := div_le_div₀ (mul_nonneg (by simp only [d] at dp; linarith) (le_trans (by positivity) M))
        (mul_le_mul (by simp only [d]; linarith) M (by positivity) (by simp only [d] at dp; linarith)) Hp (by linarith)

end Glaze.Game.Grid.Narrow
