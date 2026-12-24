import Ml87.Glaze.Common.Tools.GaussFraction
import Ml87.Glaze.Common.Tools.GaussBand
import Mathlib.MeasureTheory.Integral.Pi
-- A copy of `Glaze.Game.Proof.UniformRealsCube` at the constants of ML-DSA-87.
/-! # The fractions of normal values are near uniform, by a second moment -/
noncomputable section
namespace Glaze.Game.UniformReals
open Common Common.Gauss Common.Gauss.OneHint MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

/-- A density with the mean 1 and the second moment at most `K` moves the mean of a function with values in `[0, 1]` by at most `√(K - 1)/2`. -/
theorem tilt_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {w h : X → ℝ} {C K : ℝ} (mw : Measurable w)
    (mh : Measurable h) (bw : ∀ x, |w x| ≤ C) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (one : ∫ x, w x ∂μ = 1) (two : ∫ x, w x ^ 2 ∂μ ≤ K) :
    |∫ x, w x * h x ∂μ - ∫ x, h x ∂μ| ≤ √(K - 1) / 2 := by
  have i {f : X → ℝ} (m : Measurable f) (B : ℝ) (b : ∀ x, |f x| ≤ B) : Integrable f μ := .of_bound m.aestronglyMeasurable B (.of_forall b)
  have bh (x) : |h x| ≤ 1 := abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have iw := i mw C bw
  have ih := i mh 1 bh
  have iwh : Integrable (fun x => w x * h x) μ := i (mw.mul mh) (C * 1) fun x => by
    rw [abs_mul]; exact mul_le_mul (bw x) (bh x) (abs_nonneg _) ((abs_nonneg _).trans (bw x))
  have iw2 : Integrable (fun x => w x ^ 2) μ := i (mw.pow_const 2) (C ^ 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bw x) 2
  have ig : Integrable (fun x => |w x - 1|) μ := (iw.sub (integrable_const 1)).abs
  set m := ∫ x, |w x - 1| ∂μ
  have m2 : m ^ 2 ≤ K - 1 := by
    have le := integral_mono (ig.const_mul (2 * m)) ((iw2.sub (iw.const_mul 2)).add (integrable_const (1 + m ^ 2))) fun x => by
      have := sq_nonneg (|w x - 1| - m)
      have := sq_abs (w x - 1)
      simp only [Pi.add_apply, Pi.sub_apply]
      nlinarith
    rw [integral_const_mul, integral_add' (iw2.sub (iw.const_mul 2)) (integrable_const _), integral_sub' iw2 (iw.const_mul 2),
      integral_const_mul, one, integral_const, probReal_univ, one_smul] at le
    nlinarith
  have e : ∫ x, w x * h x ∂μ - ∫ x, h x ∂μ = ∫ x, (w x - 1) * (h x - 1 / 2) ∂μ := by
    have : (fun x => (w x - 1) * (h x - 1 / 2)) = fun x => (w x * h x - h x) - (1 / 2 * w x - 1 / 2) := funext fun x => by ring
    have i₁ : Integrable (fun x => w x * h x - h x) μ := iwh.sub ih
    have i₂ : Integrable (fun x => 1 / 2 * w x - 1 / 2) μ := (iw.const_mul _).sub (integrable_const _)
    rw [this, integral_sub i₁ i₂, integral_sub iwh ih,
      integral_sub (iw.const_mul _) (integrable_const _), integral_const_mul, one, integral_const, probReal_univ, one_smul]
    ring
  rw [e]
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (ig.mul_const (1 / 2))
    (.of_forall fun x => ?_))).trans ?_
  · show |(w x - 1) * (h x - 1 / 2)| ≤ |w x - 1| * (1 / 2)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [h0 x], by linarith [h1 x]⟩) (abs_nonneg _)
  · rw [integral_mul_const]
    linarith [le_sqrt_of_sq_le m2]

/-- The uniform distribution on `[-1/2, 1/2)`. -/
def cell : Measure ℝ := volume.restrict (Set.Ico (-1 / 2) (1 / 2))
instance : IsProbabilityMeasure cell := ⟨by simp [cell]; norm_num⟩
/-- The density of the fraction of a normal value. -/
def ripple (a f : ℝ) : ℝ := theta a (-f) / (a * √(2 * π))
theorem measurable_ripple (a : ℝ) : Measurable (ripple a) := ((measurable_theta a).comp measurable_neg).div_const _
theorem ripple_near {a : ℝ} (ha : 0 < a) (f : ℝ) : |ripple a f - 1| ≤ delta a := by
  have p : 0 < a * √(2 * π) := by positivity
  rw [ripple, div_sub_one p.ne', abs_div, abs_of_pos p, div_le_iff₀' p]
  exact theta_abs_sub_le ha _
theorem ripple_nonneg {a : ℝ} (ha : 0 < a) (f : ℝ) : 0 ≤ ripple a f := div_nonneg (theta_pos ha _).le (by positivity)
theorem ripple_le {a : ℝ} (ha : 0 < a) (f : ℝ) : ripple a f ≤ 1 + delta a := by linarith [(abs_le.1 (ripple_near ha f)).2]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℝ}
theorem lintegral_frac (ha : ∀ i, 0 < a i) {G : (ι → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G (frac e) ∂Gd 0 a = ∫⁻ f, .ofReal (∏ i, ripple (a i) (f i)) * G f ∂Measure.pi fun _ => cell := by
  have hi : Measurable fun e : ι → ℝ => ind (rnd e = 0) := (measurable_of_countable fun s : ι → ℤ => ind (s = 0)).comp measurable_rnd
  have hφ (j : ι → ℤ) : Measurable fun f : ι → ℝ => ENNReal.ofReal (phi a ((fun i => (j i : ℝ)) + f)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  refine (lintegral_cells ha (fun f _ => G f) fun _ => hG).trans ?_
  rw [← lintegral_tsum fun j => (hi.fun_mul ((hφ j).fun_mul hG)).aemeasurable, cell, ← Measure.restrict_pi_pi, ← volume_pi,
    ← lintegral_indicator (.univ_pi fun _ => measurableSet_Ico)]
  refine lintegral_congr fun f => ?_
  have := isProbabilityMeasure_D ha (-f)
  have h1 : ∑' j, D a (-f) {j} = 1 := by
    rw [← measure_univ (μ := D a (-f)), ← lintegral_one, lintegral_countable']; simp
  have r : rnd f = 0 ↔ f ∈ Set.univ.pi fun _ => Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
    simp only [funext_iff, rnd, Pi.zero_apply, round_eq_zero_iff, Set.mem_univ_pi, neg_div]
  by_cases hf : f ∈ Set.univ.pi fun _ => Set.Ico (-1 / 2 : ℝ) (1 / 2)
  · simp only [Set.indicator_of_mem hf, ind_pos (r.2 hf), one_mul, ENNReal.tsum_mul_right, phi_eq_mass ha, ENNReal.tsum_mul_left, h1,
      mul_one, ripple]
  · simp only [Set.indicator_of_notMem hf, ind_neg (mt r.1 hf), zero_mul, tsum_zero]
omit [DecidableEq ι] in
theorem measurable_ripples : Measurable fun f : ι → ℝ => ∏ i, ripple (a i) (f i) :=
  Finset.measurable_prod _ fun i _ => (measurable_ripple _).comp (measurable_pi_apply i)
theorem integral_ripples (ha : ∀ i, 0 < a i) : ∫ f, ∏ i, ripple (a i) (f i) ∂(Measure.pi fun _ => cell) = 1 := by
  have := lintegral_frac ha (G := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at this
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun f => prod_nonneg fun i _ => ripple_nonneg (ha i) _)
    measurable_ripples.aestronglyMeasurable, ← this, ENNReal.toReal_one]
theorem integral_ripple {a : ℝ} (ha : 0 < a) : ∫ f, ripple a f ∂cell = 1 := by
  have := integral_ripples (ι := Unit) (a := fun _ => a) fun _ => ha
  rwa [integral_fintype_prod_eq_prod fun _ : Unit => ripple a, Fintype.prod_unique] at this
theorem integral_ripple_sq {a : ℝ} (ha : 0 < a) : ∫ f, ripple a f ^ 2 ∂cell ≤ 1 + delta a ^ 2 := by
  have i : Integrable (ripple a) cell := .of_bound (measurable_ripple a).aestronglyMeasurable (1 + delta a) (.of_forall fun f => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ripple_nonneg ha f)]; exact ripple_le ha f)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((i.const_mul 2).add (integrable_const (delta a ^ 2 - 1)))
    (.of_forall fun f => ?_)).trans_eq ?_
  · have := sq_le_sq' (abs_le.1 (ripple_near ha f)).1 (abs_le.1 (ripple_near ha f)).2
    simp only [Pi.add_apply]
    nlinarith
  · rw [integral_add' (i.const_mul 2) (integrable_const _), integral_const_mul, integral_ripple ha, integral_const, probReal_univ, one_smul]
    ring
/-- Normal fractions against uniform ones. -/
theorem frac_near (ha : ∀ i, 0 < a i) {H : (ι → ℝ) → ℝ≥0∞} (m : Measurable H) (one : ∀ f, H f ≤ 1) :
    |(∫⁻ e, H (frac e) ∂Gd 0 a).toReal - (∫⁻ f, H f ∂Measure.pi fun _ => cell).toReal| ≤ √(∏ i, (1 + delta (a i) ^ 2) - 1) / 2 := by
  have top (f) : H f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (one f)
  have p (f : ι → ℝ) : 0 ≤ ∏ i, ripple (a i) (f i) := prod_nonneg fun i _ => ripple_nonneg (ha i) _
  rw [lintegral_frac ha m, ← integral_toReal m.aemeasurable (.of_forall fun f => (top f).lt_top),
    ← integral_toReal (measurable_ripples.ennreal_ofReal.fun_mul m).aemeasurable
      (.of_forall fun f => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (top f).lt_top)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (p _)]
  refine tilt_le _ (C := ∏ i, (1 + delta (a i))) measurable_ripples m.ennreal_toReal (fun f => ?_) (fun _ => ENNReal.toReal_nonneg)
    (fun f => ENNReal.toReal_mono ENNReal.one_ne_top (one f)) (integral_ripples ha) ?_
  · rw [abs_of_nonneg (p f)]
    exact prod_le_prod₀ (fun i _ => ripple_nonneg (ha i) _) fun i _ => ripple_le (ha i) _
  · simp only [← prod_pow]
    rw [integral_fintype_prod_eq_prod fun i f => ripple (a i) f ^ 2]
    exact prod_le_prod₀ (fun i _ => integral_nonneg fun _ => sq_nonneg _) fun i _ => integral_ripple_sq (ha i)
/-- The same for a pair of vectors at two deviations. -/
theorem frac_near₂ {s : ℝ × ℝ} (h₁ : 0 < s.1) (h₂ : 0 < s.2) {H : Vec 7 ℝ × Vec 8 ℝ → ℝ≥0∞} (m : Measurable H) (one : ∀ f, H f ≤ 1) :
    |(∫⁻ e, H (frac e.1, frac e.2) ∂(normal 7 s.1).prod (normal 8 s.2)).toReal -
      (∫⁻ f, H f ∂(Measure.pi fun _ => cell).prod (Measure.pi fun _ => cell)).toReal| ≤
      √((1 + delta s.1 ^ 2) ^ 1792 * (1 + delta s.2 ^ 2) ^ 2048 - 1) / 2 := by
  let a : Fin (7 * 256) ⊕ Fin (8 * 256) → ℝ := Sum.elim (fun _ => s.1) fun _ => s.2
  have ha : ∀ i, 0 < a i := by rintro (i | i); exacts [h₁, h₂]
  have hp := measurePreserving_sumPiEquivProdPi fun i => gaussianReal 0 (sq0 (a i))
  have hc := measurePreserving_sumPiEquivProdPi fun _ : Fin (7 * 256) ⊕ Fin (8 * 256) => cell
  have hm : (Measure.pi fun i => gaussianReal 0 (sq0 (a (.inl i)))).prod
      (Measure.pi fun i => gaussianReal 0 (sq0 (a (.inr i)))) = (normal 7 s.1).prod (normal 8 s.2) := by
    rw [normal_eq_Gd, normal_eq_Gd]; rfl
  rw [← hm, ← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), ← hc.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (frac_near ha (H := fun f => H (fun i => f (.inl i), fun i => f (.inr i))) (m.comp (by fun_prop)) fun _ => one _).trans_eq ?_
  simp only [Fintype.prod_sum_type, a, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin]

end Glaze.Game.UniformReals
