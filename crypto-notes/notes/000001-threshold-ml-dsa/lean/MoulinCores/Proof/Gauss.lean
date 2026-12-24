import MoulinCores.Proof.Plan
import Common.Tools.GaussConv
import Common.Tools.Given
import Common.Smoothing.Proof.Image

/-! # Sums of noise, the draw in two steps, and even images -/
noncomputable section
namespace MoulinCores
open Common Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile}

/-! ## Factors -/
/-- The price of one sum of two Gaussians on the integers. -/
def ripple : ℝ≥0∞ := .ofReal ((1 + delta 3) / (1 - delta 3))
/-- A bound on many such prices. -/
def slight : ℝ≥0∞ := .ofReal (1 + bits 200)
/-- The factor of a good matrix. -/
def evenFactor : ℝ≥0∞ := .ofReal ((1 + 1 / 2 ^ 111) / (1 - 1 / 2 ^ 111))

theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by rw [bits, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
theorem Sums.bits_pos (x : ℝ) : 0 < bits x := Real.rpow_pos_of_pos two_pos _
theorem one_le_ripple : 1 ≤ ripple := by
  have := delta_nonneg 3; have := delta_lt_one (a := 3) (by norm_num)
  exact ENNReal.one_le_ofReal.2 ((one_le_div (by linarith)).2 (by linarith))
theorem one_le_slight : 1 ≤ slight := ENNReal.one_le_ofReal.2 (by linarith [Sums.bits_pos 200])
theorem one_le_evenFactor : 1 ≤ evenFactor := ENNReal.one_le_ofReal.2 (by norm_num)
theorem one_le_smoothFactor : 1 ≤ smoothFactor := by
  have e : bits 110 = 1 / 2 ^ 110 := by exact_mod_cast bits_nat 110
  rw [smoothFactor, e]; norm_num
theorem ripple_pow_le {n : ℕ} (hn : n ≤ 2 ^ 21) : ripple ^ n ≤ slight := by
  have d0 := delta_nonneg 3
  have d1 : delta 3 ≤ 1 / 2 ^ 255 := delta_three_le.trans (by
    rw [show (1 / 2 ^ 255 : ℝ) = 2 ^ (-(255 : ℝ)) by rw [← bits]; exact_mod_cast (bits_nat 255).symm]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  have e : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast bits_nat 200
  have n1 : (n : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set d := delta 3
  have small : n * (2 * d) ≤ 1 / 2 ^ 233 := by nlinarith
  have h1 : (1 + d) / (1 - d) ≤ (1 - 2 * d)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by linarith [show (1 / 2 ^ 255 : ℝ) < 1 / 4 by norm_num])
      (by linarith [show (1 / 2 ^ 255 : ℝ) < 1 / 4 by norm_num])]
    nlinarith
  have h2 : 1 - n * (2 * d) ≤ (1 - 2 * d) ^ n := by
    have := one_add_mul_le_pow (a := -(2 * d)) (by linarith [show (1 / 2 ^ 255 : ℝ) < 1 / 4 by norm_num]) n
    simpa only [mul_neg, ← sub_eq_add_neg] using this
  have h3 : 0 < 1 - n * (2 * d) := by linarith [show (1 / 2 ^ 233 : ℝ) < 1 by norm_num]
  have h0 : 0 ≤ (1 + d) / (1 - d) := div_nonneg (by linarith) (by linarith [show (1 / 2 ^ 255 : ℝ) < 1 by norm_num])
  rw [ripple, slight, ← ENNReal.ofReal_pow h0, e]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ h0 h1 n).trans ?_)
  rw [inv_pow]
  refine (inv_anti₀ h3 h2).trans ?_
  rw [inv_le_comm₀ h3 (by norm_num)]
  refine le_trans ?_ (sub_le_sub_left small 1)
  norm_num
/-- The smoothing factor has room for a good matrix and eight sums. -/
theorem factor_le : evenFactor * slight ^ 8 ≤ .ofReal smoothFactor := by
  have e : bits 110 = 1 / 2 ^ 110 := by exact_mod_cast bits_nat 110
  have e' : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast bits_nat 200
  rw [evenFactor, slight, smoothFactor, e, e', ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem factor_le' {n : ℕ} (hn : n ≤ 8) : evenFactor * slight ^ n ≤ .ofReal smoothFactor :=
  (mul_le_mul_right (pow_le_pow_right₀ one_le_slight hn) _).trans factor_le

/-! ## A draw, split on its image -/
/-- A draw is a draw of its image, and then a draw given the image. -/
theorem mean_split {α β : Type} (d : PMF α) (f : α → β) (φ : β → α → ℝ≥0∞) :
    mean d (fun y => φ (f y) y) = mean (d.map f) fun w => mean (given d (f · = w)) (φ w) := by
  have e (w : β) : d.map f w * mean (given d (f · = w)) (φ w) = mean d fun y => if f y = w then φ w y else 0 := by
    rw [← mul_mean_given, ← mean_ind_eq, mean_map, mean_ind]
  rw [mean, mean]
  simp only [e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f y) fun w hw => if_neg (Ne.symm hw), if_pos rfl]
theorem split_eq {α β : Type} (d : PMF α) (f : α → β) :
    d.map (fun y => (f y, y)) = (d.map f).bind fun w => (given d (f · = w)).map (w, ·) :=
  ext_mean fun g => by
    rw [mean_map, mean_bind, mean_split d f fun w y => g (w, y)]
    simp only [mean_map]
/-- If the image is within `k` of `u`, then the image may be drawn first from `u`. -/
theorem ratioLe_split {α β : Type} {k : ℝ≥0∞} {d : PMF α} {f : α → β} {u : PMF β} (h : RatioLe k (d.map f) u) :
    RatioLe k (d.map fun y => (f y, y)) (u.bind fun w => (given d (f · = w)).map (w, ·)) := split_eq d f ▸ h.bind_left _
theorem ratioLe_split' {α β : Type} {k : ℝ≥0∞} {d : PMF α} {f : α → β} {u : PMF β} (h : RatioLe k u (d.map f)) :
    RatioLe k (u.bind fun w => (given d (f · = w)).map (w, ·)) (d.map fun y => (f y, y)) := split_eq d f ▸ h.bind_left _

/-! ## Widths -/
theorem pow_le_pow_left₀_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2
theorem Sums.stepSize_ge {k : ℕ} (hk : Scale k) : 20000 ≤ stepSize k := by
  rcases hk with rfl | rfl | rfl <;> norm_num [stepSize, q]
theorem smoothing_ge {k : ℕ} (hk : Scale k) : 20000 ^ 2 ≤ smoothing k := by
  have := Sums.stepSize_ge hk
  rw [smoothing]; nlinarith
theorem Profile.sure_pos (p : Profile) : 0 < p.sure := lt_of_lt_of_le one_pos (le_max_left _ _)
theorem Profile.Ok.sure_le (ok : p.Ok) : p.sure ≤ 256 := by have := ok.sizes.2.1; unfold Profile.sure; omega
/-- With `h₀` or more honest signers, the summed variances pass `V_s + 32 · 1183²` and `1200²`. -/
theorem Profile.Ok.summed (ok : p.Ok) {h : ℕ} (hh : p.sure ≤ h) :
    smoothing p.k + 32 * 1183 ^ 2 ≤ h * p.dev.1 ^ 2 ∧ 1200 ^ 2 ≤ h * p.dev.2 ^ 2 := by
  have s0 : (0 : ℝ) < p.sure := by exact_mod_cast p.sure_pos
  have s1 : (p.sure : ℝ) ≤ h := by exact_mod_cast hh
  have v := smoothing_ge ok.scale
  have key (a d : ℝ) (ha : 0 ≤ a) (hd : √(a / p.sure) ≤ d) : a ≤ h * d ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ s0] at this
    nlinarith [sq_nonneg d]
  exact ⟨key _ _ (by linarith) ok.widths.1, key _ _ (by norm_num) ok.widths.2⟩
theorem Profile.Ok.dev_ge (ok : p.Ok) : 75 ≤ p.dev.1 ∧ 75 ≤ p.dev.2 := by
  have h := ok.summed ok.sure_le
  have v := smoothing_ge ok.scale
  have a : 0 ≤ p.dev.1 := (Real.sqrt_nonneg _).trans ok.widths.1
  have b : 0 ≤ p.dev.2 := (Real.sqrt_nonneg _).trans ok.widths.2
  push_cast at h
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
theorem Profile.Ok.rest_ge (ok : p.Ok) {h : ℕ} (hh : p.sure ≤ h) :
    √32 * 1183 ≤ √(h * p.dev.1 ^ 2 - smoothing p.k) ∧ √32 * 1183 ≤ √h * p.dev.1 ∧ 1183 ≤ √h * p.dev.2 := by
  obtain ⟨a, b⟩ := ok.summed hh
  obtain ⟨c, d⟩ := ok.dev_ge
  have v := smoothing_ge ok.scale
  have e : (√32 * 1183 : ℝ) ^ 2 = 32 * 1183 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have sq (x : ℝ) : (√h * x) ^ 2 = h * x ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)]
  refine ⟨Real.le_sqrt_of_sq_le (by linarith), ?_, ?_⟩
  · exact pow_le_pow_left₀_sq (by positivity) (by rw [e, sq]; linarith)
  · exact pow_le_pow_left₀_sq (by positivity) (by rw [sq]; linarith)

/-! ## Sums -/
/-- The noise of `n` signers in one draw, around `(c, 0)`. -/
def wide (σ : ℝ × ℝ) (n : ℕ) (c : Vec 5 ℝ) : PMF Pair := indep₂ (fun i => gauss (√n * σ.1) (c i)) fun _ => gauss (√n * σ.2)
theorem response_eq (π : Plan p) (u : Vec 5 ℝ) :
    π.response u = table.bind fun x => wide p.dev #π.honest fun i => stepSize p.k * x i + π.offset u i := rfl
theorem noise_eq (a : Vec 5 Short) (u : Vec 5 ℝ) : p.noise a u = wide p.dev 1 fun i => q * (a i).val / 2 ^ 17 + u i := by
  simp only [Profile.noise, wide, Nat.cast_one, Real.sqrt_one, one_mul]
theorem conv_indep₂ (a a' : Fin (5 * 256) → PMF ℤ) (b b' : Fin (6 * 256) → PMF ℤ) :
    conv (indep₂ a b) (indep₂ a' b') = indep₂ (fun i => conv (a i) (a' i)) fun i => conv (b i) (b' i) :=
  ext_mean fun g => by
    rw [mean_indep₂, ← conv_each, ← conv_each]
    simp only [conv, mean_bind', mean_pure', mean_indep₂]
    refine congrArg _ (funext fun x => ?_)
    exact mean_comm _ _ _
theorem conv_ripple {a b c : ℝ} (ha : 75 ≤ a) (hb : 75 ≤ b) (hc : 0 < c) (h : c ^ 2 = a ^ 2 + b ^ 2) (u v : ℝ) :
    RatioLe ripple (conv (gauss a u) (gauss b v)) (gauss c (u + v)) ∧ RatioLe ripple (gauss c (u + v)) (conv (gauss a u) (gauss b v)) := by
  refine conv_gauss (by linarith) (by linarith) hc h (by norm_num) ?_ u v
  refine pow_le_pow_left₀_sq (by positivity) ?_
  have a2 : 75 ^ 2 ≤ a ^ 2 := by nlinarith
  have b2 : 75 ^ 2 ≤ b ^ 2 := by nlinarith
  rw [mul_pow, mul_pow, h]; nlinarith
/-- One more signer. -/
theorem conv_wide {σ : ℝ × ℝ} (h1 : 75 ≤ σ.1) (h2 : 75 ≤ σ.2) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c c' : Vec 5 ℝ) :
    RatioLe (ripple ^ 2816) (conv (wide σ m c) (wide σ n c')) (wide σ (m + n) (c + c')) := by
  have one (n : ℕ) (hn : 0 < n) {s : ℝ} (hs : 75 ≤ s) : 75 ≤ √n * s := by
    have : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    nlinarith
  have step {s : ℝ} (hs : 75 ≤ s) (u v : ℝ) := (conv_ripple (one m hm hs) (one n hn hs) (c := √(m + n : ℕ) * s)
    (by linarith [one (m + n) (by omega) hs]) (by
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring) u v).1
  rw [wide, wide, conv_indep₂, show 2816 = 1280 + 1536 from rfl, pow_add]
  exact ratioLe_indep₂ (fun i => step h1 _ _) fun i => by simpa using step h2 0 0
/-- A shift of the centre by integers. -/
theorem wide_add_int {σ : ℝ × ℝ} (h1 : σ.1 ≠ 0) {n : ℕ} (hn : 0 < n) (c : Vec 5 ℝ) (t : Vec 5 ℤ) :
    wide σ n (fun i => c i + t i) = (wide σ n c).map (· + (t, 0)) := ext_mean fun g => by
  have : √(n : ℝ) * σ.1 ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)) h1
  rw [mean_map, wide, wide, mean_indep₂, mean_indep₂, ← each_gauss_map_add fun _ => this, mean_map]
  simp only [Prod.mk_add_mk, add_zero]

/-! ## Two steps against one -/
theorem bind_gauss {a b : ℝ} (hb : b ≠ 0) (u : ℝ) : (gauss a u).bind (fun z => gauss b z) = conv (gauss a u) (gauss b 0) :=
  ext_mean fun g => by
    simp only [conv, mean_bind, mean_bind', mean_pure']
    refine congrArg _ (funext fun z => ?_)
    have := gauss_map_add hb 0 z
    rw [zero_add] at this
    rw [← this, mean_map]
    simp only [add_comm]
theorem each_bind {α β : Type} : ∀ (n : ℕ) (d : Fin n → PMF α) (f : Fin n → α → PMF β),
    (each n d).bind (fun x => each n fun i => f i (x i)) = each n fun i => (d i).bind (f i)
  | 0, _, _ => by simp [each]
  | n + 1, d, f => ext_mean fun g => by
    have ih := each_bind n (fun i => d i.succ) fun i => f i.succ
    simp only [each, mean_bind, mean_bind', mean_pure', Fin.cons_zero, Fin.cons_succ, ← ih]
    exact congrArg _ (funext fun a => mean_comm _ _ _)
theorem twoSteps_eq (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) (o : Vec 5 ℝ) (x : Vec 5 ℤ) :
    (smoothed p.k o x).bind π.rest = indep₂ (fun i => conv (gauss √(smoothing p.k) (stepSize p.k * x i + o i))
      (gauss √(#π.honest * p.dev.1 ^ 2 - smoothing p.k) 0)) fun _ => gauss (√(#π.honest) * p.dev.2) := by
  have r : √(#π.honest * p.dev.1 ^ 2 - smoothing p.k) ≠ 0 := (lt_of_lt_of_le (by positivity) (ok.rest_ge hs).1).ne'
  simp only [← bind_gauss r]
  refine ext_mean fun g => ?_
  rw [mean_indep₂, ← each_bind, mean_bind, mean_bind, smoothed]
  simp only [Plan.rest, mean_indep₂]
/-- The noise in one draw, and in two steps through the smoothed value, in both orders. -/
theorem twoSteps (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) (o : Vec 5 ℝ) (x : Vec 5 ℤ) :
    RatioLe slight (wide p.dev #π.honest fun i => stepSize p.k * x i + o i) ((smoothed p.k o x).bind π.rest) ∧
    RatioLe slight ((smoothed p.k o x).bind π.rest) (wide p.dev #π.honest fun i => stepSize p.k * x i + o i) := by
  obtain ⟨a, b, -⟩ := ok.rest_ge hs
  have v := smoothing_ge ok.scale
  have s32 : (75 : ℝ) ≤ √32 * 1183 := by nlinarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 32 by norm_num)]
  have c (i) := conv_ripple (a := √(smoothing p.k)) (Real.le_sqrt_of_sq_le (by linarith)) (s32.trans a) (c := √(#π.honest) * p.dev.1)
    (by linarith) (by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith [(ok.summed hs).1])]
      ring) (stepSize p.k * x i + o i) 0
  simp only [add_zero] at c
  have le : ripple ^ 1280 * 1 ^ 1536 ≤ slight := by rw [one_pow, mul_one]; exact ripple_pow_le (by norm_num)
  rw [twoSteps_eq ok hs]
  exact ⟨(ratioLe_indep₂ (fun i => (c i).2) fun _ => .refl _).mono le, (ratioLe_indep₂ (fun i => (c i).1) fun _ => .refl _).mono le⟩
/-- The response in one draw, and in two steps. -/
theorem response_twoSteps (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) (u : Vec 5 ℝ) :
    RatioLe slight (π.response u) ((table.bind (smoothed p.k (π.offset u))).bind π.rest) ∧
    RatioLe slight ((table.bind (smoothed p.k (π.offset u))).bind π.rest) (π.response u) := by
  rw [response_eq, PMF.bind_bind]
  exact ⟨.bind_right _ fun x _ => (twoSteps ok hs _ x).1, .bind_right _ fun x _ => (twoSteps ok hs _ x).2⟩

/-! ## Even images -/
theorem Good.smooths {A : Mat} (g : Good A) : Smoothing.Smooths (1 / 2 ^ 111) (√32 * 1183) 1183 A :=
  Smoothing.even_smooths _ _ _ A (by positivity) (by norm_num) (by norm_num) g
theorem rest_even (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) {A : Mat} (g : Good A) (z : Vec 5 ℤ) :
    RatioLe evenFactor ((π.rest z).map (image A)) (unif _) ∧ RatioLe evenFactor (unif _) ((π.rest z).map (image A)) :=
  g.smooths (fun _ => √(#π.honest * p.dev.1 ^ 2 - smoothing p.k), fun _ => √(#π.honest) * p.dev.2) (fun i => z i, 0)
    (fun _ => (ok.rest_ge hs).1) fun _ => (ok.rest_ge hs).2.2
theorem wide_even (ok : p.Ok) {h : ℕ} (hs : p.sure ≤ h) {A : Mat} (g : Good A) (c : Vec 5 ℝ) :
    RatioLe evenFactor ((wide p.dev h c).map (image A)) (unif _) ∧ RatioLe evenFactor (unif _) ((wide p.dev h c).map (image A)) :=
  g.smooths (fun _ => √h * p.dev.1, fun _ => √h * p.dev.2) (c, 0) (fun _ => (ok.rest_ge hs).2.1) fun _ => (ok.rest_ge hs).2.2
theorem response_even (ok : p.Ok) {π : Plan p} (hs : p.sure ≤ #π.honest) {A : Mat} (g : Good A) (u : Vec 5 ℝ) :
    RatioLe evenFactor ((π.response u).map (image A)) (unif _) ∧ RatioLe evenFactor (unif _) ((π.response u).map (image A)) := by
  rw [response_eq, PMF.map_bind, ← PMF.bind_const table (unif (Vec 6 Fq))]
  exact ⟨.bind_right _ fun x _ => (wide_even ok hs g _).1, .bind_right _ fun x _ => (wide_even ok hs g _).2⟩

end MoulinCores
