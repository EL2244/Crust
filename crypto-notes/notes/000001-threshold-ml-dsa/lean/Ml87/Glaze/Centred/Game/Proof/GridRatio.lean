import Ml87.Glaze.Centred.Game.Proof.GridTotal
-- A copy of `Ml87.Glaze.Game.Proof.GridRatio` for lists of rows, files and three widths.
/-! # The ratio of the mass under the map to the true mass -/
noncomputable section
namespace Glaze.Game.Grid
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (rho_sqrt tsum_rho join)
open Finset (univ range)
open scoped ENNReal
variable {ι : Type} [Fintype ι] (p : ℝ) (V : ι → ℝ) (v g : ℝ)

/-- The ratio at the centre `c` and the value `s` of the piece. -/
def ratio (c : ℝ) (s : ℤ) : ℝ := theta √v c / (theta √(4096 * (v - g)) 0 * (√g * √(2 * π))) *
  ∑' e : ℤ, rho √(4096 * (v - g) * g / v) (e - 64 * (v - g) * (s - c) / v) / level p V v g e
/-- Bounds on the waves: `D` on the first wave of the true normaliser, `D'` on the first wave of the sum of all weights after the sum over the
grid, `A` on their difference, `ε` on all waves, and `η` on the later waves after the sum over the grid. -/
structure Sizes (D D' A ε η : ℝ) : Prop where
  true : 2 * fall v 1 ≤ D ∧ D ≤ 0.00035
  first : height p V v g 1 * fall ((v - g) * g / v) 1 ≤ D' ∧ D' ≤ 0.00035
  apart : |2 * fall v 1 - height p V v g 1 * fall ((v - g) * g / v) 1| ≤ A
  all : ∑ k ∈ range 32, height p V v g (k + 1) ≤ ε ∧ ε ≤ 0.001
  later : ∑ k ∈ range 31, height p V v g (k + 2) * fall ((v - g) * g / v) (k + 2) ≤ η ∧ η ≤ 0.00002
variable {p V v g} {D D' A ε η : ℝ}

theorem mapped_eq (h : Facts p V v g) (hε : ∑ k ∈ range 32, height p V v g (k + 1) ≤ 1 / 1000) (y : ι → ℤ) (s : ℤ) :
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

theorem fall_small {W t : ℝ} (h : 1.25 ≤ W * t ^ 2) : 3 * fall W t ≤ 2 / 10 ^ 10 := by
  have e : fall W t ≤ (exp 1 ^ 24)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]; exact exp_le_exp.2 (by push_cast; nlinarith [pi_sq_gt])
  have := e.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [exp_one_gt_d9]) 24))
  norm_num at this ⊢; linarith
theorem sum_near {φ f f' : ℤ → ℝ} {a b τ : ℝ} (h0 : ∀ e, 0 ≤ φ e) (ha : HasSum φ a) (hb : HasSum (fun e => φ e * f' e) b)
    (h : ∀ e, |f e - f' e| ≤ τ) : |∑' e, φ e * f e - b| ≤ τ * a := by
  have le (e) : ‖φ e * (f e - f' e)‖ ≤ τ * φ e := by
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (h0 e), mul_comm]; exact mul_le_mul_of_nonneg_right (h e) (h0 e)
  have s := (Summable.of_norm_bounded (ha.mul_left τ).summable le).hasSum
  have := (hb.add s).tsum_eq
  simp only [← mul_add, add_sub_cancel] at this
  rw [this, add_sub_cancel_left]
  exact tsum_of_norm_bounded (ha.mul_left τ) le
theorem inv_near {Z T ε : ℝ} (h : |Z - (1 + T)| ≤ 1 / 10 ^ 10) (h' : |Z - 1| ≤ ε + 1 / 10 ^ 10) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 0.001) :
    |Z⁻¹ - (1 - T)| ≤ 1.0015 * ε ^ 2 + 2 / 10 ^ 10 := by
  have lo : 0.9989 ≤ Z := by linarith [(abs_le.1 h').1]
  have e : Z⁻¹ = 2 - Z + (Z - 1) ^ 2 / Z := by field_simp; ring
  have q : (Z - 1) ^ 2 / Z ≤ 1.0015 * ε ^ 2 + 1 / 10 ^ 10 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_le_sq' (abs_le.1 h').1 (abs_le.1 h').2, mul_le_mul_of_nonneg_left lo (sq_nonneg ε)]
  have q0 : 0 ≤ (Z - 1) ^ 2 / Z := div_nonneg (sq_nonneg _) (by linarith)
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2, sq_nonneg ε]
theorem product_near {F H M f m r t : ℝ} (hF : |F - (1 + f)| ≤ 2 / 10 ^ 10) (hf : |f| ≤ D) (D1 : D ≤ 0.00035) (hH : |H - 1| ≤ 2 / 10 ^ 10)
    (hM : |M - (1 - m)| ≤ r + 1 / 10 ^ 9) (hm : |m| ≤ D') (rt : r ≤ t) (t1 : D' + t ≤ 0.001) :
    |F * M / H - (1 + f - m)| ≤ r + D * (D' + t) + 1 / 10 ^ 8 := by
  have M1 : |M - 1| ≤ D' + t + 1 / 10 ^ 9 := by rw [abs_le] at *; constructor <;> linarith [hM.1, hM.2, hm.1, hm.2]
  have M2 : |M| ≤ 2 := by rw [abs_le] at *; constructor <;> linarith [M1.1, M1.2]
  have F2 : |F| ≤ 2 := by rw [abs_le] at *; constructor <;> linarith [hF.1, hF.2, hf.1, hf.2]
  have H1 : 1 / 2 ≤ H := by linarith [(abs_le.1 hH).1]
  have a : |(F - (1 + f)) * M| ≤ 2 / 10 ^ 10 * 2 := by rw [abs_mul]; gcongr
  have b : |f * (M - 1)| ≤ D * (D' + t + 1 / 10 ^ 9) := by rw [abs_mul]; gcongr; exact (abs_nonneg _).trans hf
  have c : |F * M / H * (H - 1)| ≤ 2 * 2 / (1 / 2) * (2 / 10 ^ 10) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (show 0 < H by linarith)]; gcongr
  rw [show F * M / H - (1 + f - m) = (F - (1 + f)) * M + f * (M - 1) + (M - (1 - m)) - F * M / H * (H - 1) by field_simp; ring]
  rw [abs_le] at a b c hM ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, hM.1, hM.2]
/-- The sum over the grid, on the scale on which it is near 1. -/
theorem grid_near (h : Facts p V v g) (z : Sizes p V v g D D' A ε η) {W : ℝ} (hW : 5 ≤ W) (κ : ∀ k, fall W (k / 64) = fall ((v - g) * g / v) k)
    (μ : ℝ) : |(∑' e : ℤ, rho √W (e - μ) / level p V v g e) / (√W * √(2 * π)) -
      (1 - height p V v g 1 * fall ((v - g) * g / v) 1 * cos (2 * π * (μ / 64)))| ≤ η + 1.002 * ε ^ 2 + 1 / 10 ^ 9 := by
  have W0 : 0 < W := by linarith
  have n0 : 0 < √W * √(2 * π) := by positivity
  have ε0 : 0 ≤ ε := (Finset.sum_nonneg fun k _ => height_nonneg _).trans z.all.1
  have s := summable_rho (sqrt_pos.2 W0) μ
  have sc (t : ℝ) : Summable fun e : ℤ => rho √W (e - μ) * cos (2 * π * (t * e)) := .of_norm_bounded s fun e => by
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (rho_pos _ _)]; exact mul_le_of_le_one_right (rho_pos _ _).le (abs_cos_le_one _)
  have waves := s.hasSum.sub (hasSum_sum (s := range 32) fun k _ => (sc ((k + 1) / 64)).hasSum.mul_left (height p V v g (k + 1)))
  simp only [mul_left_comm (height _ _ _ _ _), ← Finset.mul_sum, ← mul_one_sub] at waves
  have one := sum_near (fun e => (rho_pos _ _).le) s.hasSum waves fun e => inv_near (level_near h e) (level_mem h z.all.1 e) ε0 z.all.2
  have N := (theta_near W0 0 (by push_cast; nlinarith [pi_sq_gt]) μ).trans (fall_small (by push_cast; linarith))
  have each (k : ℕ) (hk : k ∈ range 32) : |height p V v g (k + 1) * ((∑' e : ℤ, rho √W (e - μ) * cos (2 * π * ((k + 1) / 64 * e))) / (√W * √(2 * π))) -
      height p V v g (k + 1) * fall ((v - g) * g / v) (k + 1) * cos (2 * π * ((k + 1) / 64 * μ))| ≤ height p V v g (k + 1) * (2 / 10 ^ 10) := by
    have k1 : (k : ℝ) ≤ 31 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have t : |((k : ℝ) + 1) / 64| ≤ 1 / 2 := by rw [abs_of_pos (by positivity)]; linarith
    have := (wave_near (by linarith : 1 / 16 ≤ W) t μ 0).trans (fall_small (by nlinarith [mul_self_le_mul_self (by norm_num) (show 1 / 2 ≤ 1 - |((k : ℝ) + 1) / 64| by linarith)]))
    simp only [add_zero, κ] at this
    rw [mul_assoc (height _ _ _ _ _), ← mul_sub, abs_mul, abs_of_nonneg (height_nonneg _)]
    exact mul_le_mul_of_nonneg_left this (height_nonneg _)
  have two := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum each)
  have rest : |∑ k ∈ range 31, height p V v g ((k + 1 : ℕ) + 1) * fall ((v - g) * g / v) ((k + 1 : ℕ) + 1) *
      cos (2 * π * (((k + 1 : ℕ) + 1) / 64 * μ))| ≤ η := ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
    have := mul_nonneg (height_nonneg (p := p) (V := V) (v := v) (g := g) (k + 2)) (fall_pos ((v - g) * g / v) (k + 2)).le
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = k + 2 by push_cast; ring, abs_mul, abs_of_nonneg this]
    exact mul_le_of_le_one_right this (abs_cos_le_one _))).trans z.later.1
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (fun k => _ * fall _ _ * cos _), ← Finset.sum_mul] at two
  simp only [← mul_div_assoc (height _ _ _ _ _), ← Finset.sum_div, Nat.cast_zero, zero_add, one_div_mul_eq_div] at two
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, theta] at N
  rw [← div_le_div_iff_of_pos_right n0, ← abs_of_pos n0, ← abs_div, abs_of_pos n0, sub_div, sub_div, mul_div_assoc] at one
  simp only [← div_eq_mul_inv] at one
  have one := one.trans (mul_le_mul_of_nonneg_left (show _ ≤ 1 + 2 / 10 ^ 10 by linarith [(abs_le.1 N).2]) (by positivity))
  rw [abs_le] at *
  constructor <;> linarith [one.1, one.2, two.1, two.2, rest.1, rest.2, N.1, N.2, sq_nonneg ε, z.all.1, z.all.2]
/-- The ratio is 1 plus the difference of two waves, up to terms of the second order. -/
theorem ratio_waves (h : Facts p V v g) (z : Sizes p V v g D D' A ε η) (c : ℝ) (s : ℤ) :
    |ratio p V v g c s - (1 + 2 * fall v 1 * cos (2 * π * c) -
      height p V v g 1 * fall ((v - g) * g / v) 1 * cos (2 * π * (c + g / v * (s - c))))| ≤
      η + 1.002 * ε ^ 2 + D * (D' + η + 2 * ε ^ 2) + 1 / 10 ^ 8 := by
  obtain ⟨⟨g0, g1⟩, ⟨v0, v1⟩, -⟩ := id h
  have hg : 0 < g := by linarith
  have hv : 0 < v := by linarith
  have hL : 0 < 4096 * (v - g) := by linarith
  have hW : 5 ≤ 4096 * (v - g) * g / v := by rw [le_div_iff₀ hv]; nlinarith [mul_le_mul (show 0.995 * v ≤ v - g by linarith) g0 (by norm_num) (by linarith)]
  have ε0 : 0 ≤ ε := (Finset.sum_nonneg fun k _ => height_nonneg _).trans z.all.1
  have M := grid_near h z hW (fun k => by unfold fall; congr 1; ring) (64 * (v - g) * (s - c) / v)
  have F := (theta_near hv 1 (by push_cast; nlinarith [pi_sq_gt]) c).trans (fall_small (by push_cast; linarith))
  have H := (theta_near hL 0 (by push_cast; nlinarith [pi_sq_gt]) 0).trans (fall_small (by push_cast; linarith))
  have wave {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (x : ℝ) : |a * cos x| ≤ b := by
    rw [abs_mul, abs_of_nonneg a0]; exact (mul_le_of_le_one_right a0 (abs_cos_le_one _)).trans ab
  simp only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add, one_mul] at F H
  rw [show 2 * π * (64 * (v - g) * (s - c) / v / 64) = s * (2 * π) - 2 * π * (c + g / v * (s - c)) by field_simp; ring,
    cos_int_mul_two_pi_sub] at M
  have := product_near F (wave (by have := fall_pos v 1; positivity) z.true.1 _) z.true.2 H M
    (wave (mul_nonneg (height_nonneg _) (fall_pos _ _).le) z.first.1 _) (t := η + 2 * ε ^ 2) (by nlinarith [sq_nonneg ε])
    (by nlinarith [z.first.2, z.later.2, z.all.2])
  rw [← add_assoc D'] at this
  convert this using 3
  have := theta_pos (sqrt_pos.2 hL) 0
  rw [ratio, sqrt_div' _ hv.le, sqrt_mul hL.le]
  field_simp
theorem ratio_near (h : Facts p V v g) (z : Sizes p V v g D D' A ε η) (c : ℝ) (s : ℤ) :
    |ratio p V v g c s - 1| ≤ A * |cos (2 * π * c)| + 6.2832 * D' * (g / v) * |s - c| +
      (η + 1.002 * ε ^ 2 + D * (D' + η + 2 * ε ^ 2) + 1 / 10 ^ 8) ∧ |ratio p V v g c s - 1| ≤ 0.00073 := by
  have w := ratio_waves h z c s
  obtain ⟨⟨d1, D1⟩, ⟨d2, D2⟩, ap, ⟨e1, e2⟩, -, η1⟩ := z
  have ε0 : 0 ≤ ε := (Finset.sum_nonneg fun k _ => height_nonneg _).trans e1
  have gv : 0 ≤ g / v := div_nonneg (by linarith [h.gap.1]) (by linarith [h.post.1])
  have a0 : 0 ≤ 2 * fall v 1 := by have := fall_pos v 1; positivity
  have b0 := mul_nonneg (height_nonneg (p := p) (V := V) (v := v) (g := g) 1) (fall_pos ((v - g) * g / v) 1).le
  generalize 2 * fall v 1 = a at *
  generalize height p V v g 1 * fall ((v - g) * g / v) 1 = b at *
  have turn : |cos (2 * π * c) - cos (2 * π * (c + g / v * (s - c)))| ≤ 6.2832 * (g / v) * |s - c| := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [show 2 * π * c - 2 * π * (c + g / v * (s - c)) = -(2 * π * (g / v) * (s - c)) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    gcongr; linarith [pi_lt_d4]
  have x : |(a - b) * cos (2 * π * c)| ≤ A * |cos (2 * π * c)| := by rw [abs_mul]; gcongr
  have y : |b * (cos (2 * π * c) - cos (2 * π * (c + g / v * (s - c))))| ≤ D' * (6.2832 * (g / v) * |s - c|) := by
    rw [abs_mul, abs_of_nonneg b0]; gcongr; linarith
  have sq : ε ^ 2 ≤ 1 / 10 ^ 6 := by nlinarith
  have dd : D * (D' + η + 2 * ε ^ 2) ≤ 0.00035 * 0.0004 := (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_right D1 (by norm_num))
  have c1 := abs_le.1 (abs_cos_le_one (2 * π * c))
  have c2 := abs_le.1 (abs_cos_le_one (2 * π * (c + g / v * (s - c))))
  rw [abs_le] at w x y
  refine ⟨abs_le.2 ⟨by linarith [w.1, x.1, y.1], by linarith [w.2, x.2, y.2]⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [w.1, w.2, mul_le_mul_of_nonneg_left c1.1 a0, mul_le_mul_of_nonneg_left c1.2 a0, mul_le_mul_of_nonneg_left c2.1 b0,
      mul_le_mul_of_nonneg_left c2.2 b0]

end Glaze.Game.Grid
