import RimeCapped.Proof.Embed.Posterior
import Common.Tools.Ring
/-! # A piece from a rounded normal value

A real normal value around a known centre, rounded to the grid at a width of two steps or more, lies near a grid Gaussian around this centre. So a game that
draws its piece from such a Gaussian embeds a sample of MLWE with a rounded secret. -/
noncomputable section
namespace RimeCapped.Embed
open Classical MeasureTheory ProbabilityTheory Real Common Common.Gauss
open JointTest (around)
open Pingo.Game.Ramp (measurable_around round_pair)
open scoped ENNReal

/-- A draw k with its copy V and a centre c that reads the copy, and the widths g of the rounding. -/
structure Model (K : Type) where
  (p : PMF K) (g : ℝ × ℝ) (V c : K → Centre → Centre)
  (g1 : 2 ≤ g.1) (g2 : 2 ≤ g.2) (mV : ∀ k, Measurable (V k)) (mc : ∀ k, Measurable (c k))
namespace Model
variable {K : Type} [Countable K] (M : Model K) {Φ : K → Centre → Pair → ℝ≥0∞}
/-- The rounding of f to the grid, around the centre c. -/
def rounding (k : K) (f V : Centre) : PMF Pair := around M.g ((1024 : ℝ) • f + M.c k V)
/-- The mean of Φ over the draw, its copy and the rounding of f. -/
def anew (Φ : K → Centre → Pair → ℝ≥0∞) (f : Centre) : ℝ≥0∞ :=
  mean M.p fun k => ∫⁻ ω, mean (M.rounding k f (M.V k ω)) (Φ k (M.V k ω)) ∂standard
/-- The same with a grid Gaussian of the widths s around the centre. -/
def drawn (s : ℝ × ℝ) (Φ : K → Centre → Pair → ℝ≥0∞) : ℝ≥0∞ :=
  mean M.p fun k => ∫⁻ ω, mean (around s (M.c k (M.V k ω))) (Φ k (M.V k ω)) ∂standard

omit [Countable K] in
theorem measurable_rounded {Ω : Type} [MeasurableSpace Ω] (k : K) {f V : Ω → Centre} (hf : Measurable f) (hV : Measurable V)
    {g : Ω → Pair → ℝ≥0∞} (hg : ∀ j, Measurable (g · j)) : Measurable fun ω => mean (M.rounding k (f ω) (V ω)) (g ω) :=
  measurable_mean (measurable_around (two_pos.trans_le M.g1).ne' (two_pos.trans_le M.g2).ne')
    ((hf.const_smul (1024 : ℝ)).add ((M.mc k).comp hV)) hg
omit [Countable K] in
theorem measurable_inner (hΦ : ∀ k j, Measurable (Φ k · j)) (k : K) :
    Measurable fun v : Centre × Centre => mean (M.rounding k v.1 (M.V k v.2)) (Φ k (M.V k v.2)) :=
  have h : Measurable fun v : Centre × Centre => M.V k v.2 := (M.mV k).comp measurable_snd
  M.measurable_rounded k measurable_fst h fun j => (hΦ k j).comp h
theorem measurable_anew (hΦ : ∀ k j, Measurable (Φ k · j)) : Measurable (M.anew Φ) :=
  measurable_mean' _ fun k => (M.measurable_inner hΦ k).lintegral_prod_right'
omit [Countable K] in
theorem anew_le (h : ∀ k V j, Φ k V j ≤ 1) (f : Centre) : M.anew Φ f ≤ 1 :=
  mean_le_one _ fun _ => (lintegral_mono fun _ => mean_le_one _ (h _ _)).trans (by simp)
omit [Countable K] in
theorem mean_anew {β : Type} [Countable β] (p : PMF β) {Φ : β → K → Centre → Pair → ℝ≥0∞} (hΦ : ∀ b k j, Measurable (Φ b k · j))
    (f : Centre) : (mean p fun b => M.anew (Φ b) f) = M.anew (fun k V j => mean p fun b => Φ b k V j) f := by
  unfold anew
  rw [mean_comm]
  refine congrArg _ (funext fun k => ?_)
  exact (lintegral_mean _ p (g := fun ω b => mean (M.rounding k f (M.V k ω)) (Φ b k (M.V k ω))) fun b =>
    M.measurable_rounded k measurable_const (M.mV k) fun j => (hΦ b k j).comp (M.mV k)).symm.trans
    (lintegral_congr fun ω => mean_comm ..)
omit [Countable K] in
/-- An integer part of f passes to the rounded value. -/
theorem anew_add (f : Centre) (r : Pair) : M.anew Φ (f + cast r) = M.anew (fun k V j => Φ k V (j + (1024 : ℤ) • r)) f := by
  have one {s : ℝ} (hs : 2 ≤ s) (u c : ℝ) (k z : ℤ) : gauss s (1024 * (u + k) + c) (z + 1024 * k) = gauss s (1024 * u + c) z := by
    rw [show 1024 * (u + k) + c = 1024 * u + c + (1024 * k : ℤ) by push_cast; ring, gauss_add_int (two_pos.trans_le hs).ne',
      add_sub_cancel_right]
  have e (k) (V : Centre) (G : Pair → ℝ≥0∞) :
      mean (M.rounding k (f + cast r) V) G = mean (M.rounding k f V) fun j => G (j + (1024 : ℤ) • r) := by
    rw [mean, mean, ← (Equiv.addRight ((1024 : ℤ) • r)).tsum_eq]
    refine tsum_congr fun j => congrArg (· * _) ?_
    rw [rounding, rounding, around, around, indep₂_apply, indep₂_apply]
    exact congrArg₂ _ (Finset.prod_congr rfl fun i _ => one M.g1 ..) (Finset.prod_congr rfl fun i _ => one M.g2 ..)
  simp only [anew, e]

theorem band : ENNReal.ofReal ((1 + delta 2) / (1 - delta 2)) ^ 2816 ≤ .ofReal (exp (2816 / 2 ^ 111)) := by
  rw [← ENNReal.ofReal_pow (div_nonneg (one_add_delta_pos _).le (Gauss.one_sub_delta_pos (by norm_num)).le), div_pow,
    ← exp_logBand (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ((logBand_two_le).trans ?_))
  calc (2 : ℝ) ^ (-100.4 : ℝ) ≤ 2 ^ (-(100 : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ _ := by rw [rpow_neg two_pos.le, rpow_natCast]; norm_num
/-- The secret has the deviations a, and the variances of secret and rounding sum to those of the widths s. -/
def Sums (a s : ℝ × ℝ) : Prop :=
  0 < a.1 ∧ 0 < a.2 ∧ 2 ≤ s.1 ∧ 2 ≤ s.2 ∧ s.1 ^ 2 = (1024 * a.1) ^ 2 + M.g.1 ^ 2 ∧ s.2 ^ 2 = (1024 * a.2) ^ 2 + M.g.2 ^ 2
variable {a s : ℝ × ℝ}
theorem near (h : M.Sums a s) (hΦ : ∀ k j, Measurable (Φ k · j)) :
    M.drawn s Φ ≤ .ofReal (exp (2816 / 2 ^ 111)) * ∫⁻ e, M.anew Φ e ∂(normal 5 a.1).prod (normal 6 a.2) ∧
      ∫⁻ e, M.anew Φ e ∂(normal 5 a.1).prod (normal 6 a.2) ≤ .ofReal (exp (2816 / 2 ^ 111)) * M.drawn s Φ := by
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := h
  have e2 : ∫⁻ e, M.anew Φ e ∂(normal 5 a.1).prod (normal 6 a.2) = mean M.p fun k =>
      ∫⁻ ω, ∫⁻ e, mean (M.rounding k e (M.V k ω)) (Φ k (M.V k ω)) ∂(normal 5 a.1).prod (normal 6 a.2) ∂standard :=
    (lintegral_mean _ _ fun k => (M.measurable_inner hΦ k).lintegral_prod_right').trans
      (congrArg _ (funext fun k => (lintegral_prod _ (M.measurable_inner hΦ k).aemeasurable).symm.trans
        (lintegral_prod_symm _ (M.measurable_inner hΦ k).aemeasurable)))
  have r (k) (V : Centre) := round_pair (M := 1024) a1 a2 one_le_two M.g1 M.g2 one_le_two b1 b2 c1 c2 (M.c k V) (Φ k V) rfl
  rw [drawn, e2, ← mean_mul, ← mean_mul]
  constructor <;> refine mean_mono _ fun k _ => ?_ <;> rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · exact lintegral_mono fun ω => (r ..).1.trans (mul_le_mul_left band _)
  · exact lintegral_mono fun ω => (r ..).2.trans (mul_le_mul_left band _)

/-- **The embedding.** The game reads the piece j by a value that ignores integer shifts and by the image of its integer part. -/
theorem embed (h : M.Sums a s) {int : Pair → Pair} (hint : ∀ j r, int (j + (1024 : ℤ) • r) = r + int j)
    {val : Mat → K → Centre → Pair → Vec 6 Fq → ℝ≥0∞} (hval : ∀ A k V j r, val A k V (j + (1024 : ℤ) • r) = val A k V j)
    (m : ∀ A k j t, Measurable (val A k · j t)) (one : ∀ A k V j t, val A k V j t ≤ 1) {D : Mat → Centre → Vec 6 Fq → ℝ≥0∞}
    (hD : ∀ A f b, D A f b = M.anew (fun k V j => val A k V j (b + image A (int j))) f) {game : (Mat → Pair → PMF (Vec 6 Fq)) → ℝ≥0∞}
    (hg : ∀ img, game img = mean (unif Mat) fun A => M.drawn s fun k V j => mean (img A j) (val A k V j)) :
    (game fun A x => pure (image A (int x))).toReal ≤
      exp (2816 / 2 ^ 111) * (mlweR a.1 a.2 D + exp (2816 / 2 ^ 111) * (game fun _ _ => unif _).toReal) ∧
    (∀ A b, Measurable (D A · b)) ∧ ∀ A f b, D A f b ≤ 1 := by
  have real {x y : Mat → ℝ≥0∞} (h : ∀ A, x A ≤ .ofReal (exp (2816 / 2 ^ 111)) * y A) (h1 : ∀ A, y A ≤ 1) :
      (mean (unif Mat) x).toReal ≤ exp (2816 / 2 ^ 111) * (mean (unif Mat) y).toReal := by
    rw [← ENNReal.toReal_ofReal (exp_pos (2816 / 2 ^ 111)).le, ← ENNReal.toReal_mul, ← mean_mul]
    refine ENNReal.toReal_mono ?_ (mean_mono _ fun A _ => h A)
    rw [mean_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ne_top _ h1)
  have sides (img : Mat → Pair → PMF (Vec 6 Fq))
      (add : ∀ A s s' (g : Vec 6 Fq → ℝ≥0∞), mean (img A s) (fun b => g (b + image A s')) = mean (img A (s + s')) g) :
      let run := (∫⁻ e, mean (unif Mat) (fun A => mean (img A (fun i => round (e.1 i), fun i => round (e.2 i)))
        (D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)))) ∂(normal 5 a.1).prod (normal 6 a.2)).toReal
      (game fun A x => img A (int x)).toReal ≤ exp (2816 / 2 ^ 111) * run ∧
        run ≤ exp (2816 / 2 ^ 111) * (game fun A x => img A (int x)).toReal := by
    let Φ (A : Mat) (k : K) (V : Centre) (j : Pair) := mean (img A (int j)) (val A k V j)
    have m' (A k j) : Measurable (Φ A k · j) := measurable_mean' _ (m A k j)
    have one' (A k V j) : Φ A k V j ≤ 1 := mean_le_one _ (one A k V j)
    have e1 (A) (f : Centre) (r : Pair) : mean (img A r) (D A f) = M.anew (Φ A) (f + cast r) := by
      rw [funext (hD A f), M.mean_anew _ fun b k j => m A k j _, anew_add]
      simp only [Φ, hint, hval, add]
    have e2 (e : Centre) : (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)) +
        cast (fun i => round (e.1 i), fun i => round (e.2 i)) = e :=
      Prod.ext (funext fun _ => sub_add_cancel ..) (funext fun _ => sub_add_cancel ..)
    simp only [e1, e2]
    rw [hg, lintegral_mean _ _ fun A => M.measurable_anew (m' A)]
    exact ⟨real (fun A => (M.near h (m' A)).1) fun A => (lintegral_mono (M.anew_le (one' A))).trans (by simp),
      real (fun A => (M.near h (m' A)).2) fun A => mean_le_one _ fun x =>
        (lintegral_mono fun _ => mean_le_one _ (one' A _ _)).trans (by simp)⟩
  refine ⟨?_, fun A b => ?_, fun A f b => ?_⟩
  · have h1 := (sides (fun A s => pure (image A s)) fun A s s' g => by rw [mean_pure', mean_pure', image_add]).1
    have h2 := (sides (fun _ _ => unif _) fun A s s' g => mean_unif_equiv (Equiv.addRight (image A s')) g).2
    exact h1.trans (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add.1 (le_abs_self _)).trans (add_le_add_right h2 _)) (exp_pos _).le)
  · simp only [hD]; exact M.measurable_anew fun k j => m ..
  · rw [hD]; exact M.anew_le (fun _ _ _ => one ..) f
end Model

theorem whole_add (j r : Pair) : whole (j + (1024 : ℤ) • r) = r + whole j := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [whole, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> omega
theorem rest_add {int : Pair → Pair} (h : ∀ j r, int (j + (1024 : ℤ) • r) = r + int j) (j r : Pair) :
    real (j + (1024 : ℤ) • r) - cast (int (j + (1024 : ℤ) • r)) = real j - cast (int j) := by
  rw [h]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [real, cast] <;> ring
/-- The widths, for a piece of variance v ≥ k given all that shows. -/
theorem room {k v : ℝ} (hk : 1 / 2 ^ 18 < k) (h : k ≤ v) : 0 < √(k - 1 / 2 ^ 18) ∧ 2 ≤ 1024 * √v ∧ 2 ≤ √(4 + 2 ^ 20 * (v - k)) ∧
    (1024 * √v) ^ 2 = (1024 * √(k - 1 / 2 ^ 18)) ^ 2 + √(4 + 2 ^ 20 * (v - k)) ^ 2 := by
  have : 1 / 512 ≤ √v := le_sqrt_of_sq_le (by linarith)
  refine ⟨sqrt_pos.2 (by linarith), by linarith, le_sqrt_of_sq_le (by linarith), ?_⟩
  rw [mul_pow, mul_pow, sq_sqrt (by linarith : 0 ≤ v), sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring
theorem lt_kept {σ pool : ℝ} (hσ : 0 < σ) (hp : 0 ≤ pool) (h : 1 / σ ^ 2 + pool < 2 ^ 18) : 1 / 2 ^ 18 < kept σ pool := by
  rw [kept, one_div]; exact inv_strictAnti₀ (by positivity) h
end RimeCapped.Embed
