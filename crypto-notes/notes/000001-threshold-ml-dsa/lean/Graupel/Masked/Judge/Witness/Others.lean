import Graupel.Masked.Judge.Witness.Misses
import Mathlib.Probability.ConditionalProbability
/-! # Cheaters that `ClaimTable` does not count, and sizes that `ClaimRow` does not list -/
noncomputable section
namespace Graupel.Masked.Judge.Witness
open Set Real MeasureTheory ProbabilityTheory

/-- The chance of a strike on a signer that shows the view of its honest draw and adds `a` to the response alone. Where the view is dither
plus a private blind, it takes `a` off the blind. This step is not in Lean, and a coin that opens after the blind is bound leaves only a
guess. -/
def quiet {V : Type} [MeasurableSpace V] (J : Test V) (σi σx a : ℝ) : ℝ :=
  ∫ p, J.strikes (p.1.2, p.1.1 + p.2 + a) ∂(J.shown σi 0).prod (normal 0 σx)

theorem quiet_le {V : Type} [MeasurableSpace V] (J : Test V) (σi : ℝ) {σx : ℝ} (hx : 0 < σx) (a : ℝ) {t : ℝ}
    (h : J.struck σi σx 0 ≤ tail t) : quiet J σi σx a ≤ tail (t - |a| / σx) := by
  have m : Measurable fun p : (ℝ × V) × ℝ => J.strikes (p.1.2, p.1.1 + p.2) := J.measurable.comp (by fun_prop)
  have ma : Measurable fun p : (ℝ × V) × ℝ => J.strikes (p.1.2, p.1.1 + p.2 + a) := J.measurable.comp (by fun_prop)
  have law : ((J.shown σi 0).prod (normal 0 σx)).map (fun p => a / σx ^ 2 * p.2) = normal 0 (|a / σx ^ 2| * |σx|) := by
    have : (fun p : (ℝ × V) × ℝ => a / σx ^ 2 * p.2) = (fun x => a / σx ^ 2 * x) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, normal_scale]
  have np := neyman_pearson (by fun_prop) law (by positivity) m (fun _ => J.nonneg _) (fun _ => J.le_one _) h
  have s : |a / σx ^ 2| * |σx| = |a| / σx := by rw [abs_div, abs_pow, abs_of_pos hx]; field_simp
  rw [mul_pow, sq_abs, sq_abs, s, integral_ratio _ (by fun_prop) m fun _ => J.nonneg _,
    lintegral_prod _ (Measurable.aemeasurable (Measurable.fun_mul (by fun_prop) m.ennreal_ofReal))] at np
  rw [quiet, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => J.nonneg _) ma.aestronglyMeasurable,
    lintegral_prod _ ma.ennreal_ofReal.aemeasurable]
  refine le_of_eq_of_le (congrArg _ (lintegral_congr fun p => ?_)) np
  have g : Measurable fun y : ℝ => ENNReal.ofReal (J.strikes (p.2, p.1 + y)) := m.ennreal_ofReal.comp measurable_prodMk_left
  have e := lintegral_tilt (a / σx ^ 2) (var σx) g
  rw [show a / σx ^ 2 * (var σx : ℝ) = 0 + a by simp only [NNReal.coe_mk]; field_simp; ring, ← gaussianReal_map_add_const,
    lintegral_map g (by fun_prop)] at e
  simp only [add_assoc]
  exact e

/-- One such signer adds the whole spike and escapes each judge at `2^-128`, and two escape at `2^-20`. -/
theorem quiet_escapes (V : Type) [MeasurableSpace V] (J : Test V) (σi : ℝ) :
    (J.struck σi sigmaX 0 ≤ 2⁻¹ ^ 128 → quiet J σi sigmaX edge ≤ 1 / 2) ∧
      (J.struck σi sigmaX 0 ≤ 2⁻¹ ^ 20 → 2 * quiet J σi sigmaX (edge / 2) ≤ 1 / 2) := by
  have x : 0 < sigmaX := by norm_num [sigmaX]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (quiet_le J σi x edge (h.trans (tail_tailInv (by positivity) (by norm_num)).ge)).trans ((tail_anti ?_).trans tail_zero.le)
    have := inv128.1
    rw [edge_eq, sigmaX]; norm_num at this ⊢; linarith
  · have a := quiet_le J σi x (edge / 2) (h.trans (tail_tailInv (by positivity) (by norm_num)).ge)
    have b := of_under (k := 2) (x := 1.7) (b := 1 / 2) (by decide +kernel) (by norm_num)
      (y := tailInv (2⁻¹ ^ 20) - |edge / 2| / sigmaX) (by have := inv20.1; rw [edge_eq, sigmaX]; norm_num at this ⊢; linarith)
    push_cast at b
    linarith

/-- The chance of a strike on a signer that draws its dither from the law `ν` and runs the code on it. -/
def drawn {V : Type} [MeasurableSpace V] (J : Test V) (ν : Measure ℝ) (σx : ℝ) : ℝ :=
  ∫ p, J.strikes (p.1.2, p.1.1 + p.2) ∂(ν.compProd J.shows).prod (normal 0 σx)

theorem drawn_cut {V : Type} [MeasurableSpace V] (J : Test V) (σi σx a : ℝ) :
    drawn J (ProbabilityTheory.cond (normal 0 σi) (Ici a)) σx ≤ J.struck σi σx 0 / (normal 0 σi).real (Ici a) := by
  have := J.markov
  have i : ∀ (m : Measure ((ℝ × V) × ℝ)) [IsFiniteMeasure m], Integrable (fun p : (ℝ × V) × ℝ => J.strikes (p.1.2, p.1.1 + p.2)) m :=
    fun m _ => Integrable.of_bound (J.measurable.comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun p => by
      rw [norm_eq_abs, abs_of_nonneg (J.nonneg _)]; exact J.le_one _)
  have e : J.struck σi σx 0 = drawn J (normal 0 σi) σx := by simp [drawn, Test.struck, Test.shown]
  have h : drawn J ((normal 0 σi).restrict (Ici a)) σx ≤ drawn J (normal 0 σi) σx := by
    conv_rhs => rw [drawn, ← Measure.restrict_add_restrict_compl (μ := normal 0 σi) (measurableSet_Ici (a := a)),
      Measure.compProd_add_left, Measure.add_prod, integral_add_measure (i _) (i _)]
    exact le_add_of_nonneg_right (integral_nonneg fun p => J.nonneg _)
  rw [e, drawn, ProbabilityTheory.cond, Measure.compProd_smul_left, Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem cut_at {V : Type} [MeasurableSpace V] (J : Test V) (f nh : ℕ) (x : ℚ) (hn : 1 ≤ nh) (hf : 1 ≤ f) (h0 : 0 ≤ x)
    (hx : shiftSq cDraw 0 f nh ≤ x * x) (ha : above 1 x (2 * f * 2⁻¹ ^ 128) = true)
    (h : J.struck (sigma / √nh) sigmaX 0 ≤ 2⁻¹ ^ 128) :
    f * drawn J (ProbabilityTheory.cond (normal 0 (sigma / √nh)) (Ici (edge / f))) sigmaX ≤ 1 / 2 := by
  have n : (0 : ℝ) < nh := by exact_mod_cast hn
  have f0 : (0 : ℝ) < f := by exact_mod_cast hf
  have s := sigma_pos
  have a := drawn_cut J (sigma / √nh) sigmaX (edge / f)
  rw [normal_Ici 0 (by positivity), sub_zero, div_div_eq_mul_div, ← draw_eq] at a
  have e := shift_eq cDraw 0 f nh
  rw [Rat.cast_zero, add_zero] at e
  have b := of_above ha zero_le_one (by positivity) (y := edge / f * √(nh * cDraw))
    (e ▸ sqrt_le_iff.2 ⟨by exact_mod_cast h0, by rw [sq]; exact_mod_cast hx⟩)
  push_cast at b
  have p : 0 < tail (edge / f * √(nh * cDraw)) := by linarith [show (0 : ℝ) < 2 * f * 2⁻¹ ^ 128 by positivity]
  refine (mul_le_mul_of_nonneg_left (a.trans (div_le_div_of_nonneg_right h p.le)) f0.le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ p]
  linarith

/-- Signers that draw from the honest law of variance `σ² / n_h`, conditioned to reach their share of the spike, escape each judge of
row 3 at 29 and 56, where `ClaimTable` has 39 and 80. -/
theorem cut_escapes (V : Type) [MeasurableSpace V] (J : Test V) :
    (J.struck (sigma / √(30 : ℕ)) sigmaX 0 ≤ 2⁻¹ ^ 128 →
      (29 : ℕ) * drawn J (ProbabilityTheory.cond (normal 0 (sigma / √(30 : ℕ))) (Ici (edge / (29 : ℕ)))) sigmaX ≤ 1 / 2) ∧
    (J.struck (sigma / √(113 : ℕ)) sigmaX 0 ≤ 2⁻¹ ^ 128 →
      (56 : ℕ) * drawn J (ProbabilityTheory.cond (normal 0 (sigma / √(113 : ℕ))) (Ici (edge / (56 : ℕ)))) sigmaX ≤ 1 / 2) :=
  ⟨cut_at J 29 30 12.56 (by omega) (by omega) (by norm_num) (by decide +kernel) (by decide +kernel),
    cut_at J 56 113 12.62 (by omega) (by omega) (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-- Row 5 counts the room under a sign coin. At 5 of 5 four cheaters add `8θ` in all. Beside each honest part from `-80000` to `3000000`
the place fails the verifier, the rule gives a bit coin, and four residuals pass under both of its values, each with the blind `-θ`. -/
theorem four_pass : ¬DisputeFits (fun f => f + 1) 4 1 ∧ ∃ θ, ∀ h ∈ Icc (-80000 : ℝ) 3000000, let z := centred (h + 8 * θ)
    θ = bound 5 5 z ∧ edge ≤ |z| ∧ 2 * fS 5 5 * θ + margin 5 5 < |z| ∧ ∀ ς ∈ ({0, 1} : Set ℝ), |ς * (2 * θ) - θ| ≤ θ := by
  have t : thin 5 5 = 2.01 * 7887.62 ^ 2 := by simp [thin, nH, sigma]
  have h1 : 89901 < honest 5 5 := by rw [honest, t]; exact lt_sqrt_of_sq_lt (by norm_num [fS, sigmaX])
  have h2 : honest 5 5 < 89903 := by rw [honest, t, sqrt_lt' (by norm_num)]; norm_num [fS, sigmaX]
  have r1 : 15814 < √(2 * thin 5 5) := by rw [t]; exact lt_sqrt_of_sq_lt (by norm_num)
  have r2 : √(2 * thin 5 5) < 15815 := by rw [t, sqrt_lt' (by norm_num)]; norm_num
  have p : 0 < honest 5 5 := by linarith
  have a : 9735 < thin 5 5 / honest 5 5 ^ 2 * (7 * honest 5 5) := by
    rw [show thin 5 5 / honest 5 5 ^ 2 * (7 * honest 5 5) = 7 * thin 5 5 / honest 5 5 by field_simp, lt_div_iff₀ p, t]; linarith
  have b : thin 5 5 / honest 5 5 ^ 2 * (7 * honest 5 5) < 9740 := by
    rw [show thin 5 5 / honest 5 5 ^ 2 * (7 * honest 5 5) = 7 * thin 5 5 / honest 5 5 by field_simp, div_lt_iff₀ p, t]; linarith
  refine ⟨fun c => ?_, 5 * √(2 * thin 5 5) + thin 5 5 / honest 5 5 ^ 2 * (7 * honest 5 5), fun h hh => ?_⟩
  · have c : edge / (4 : ℕ) ≤ bound 5 5 edge := c
    have m := mul_le_mul_of_nonneg_left (min_le_right |edge| (7 * honest 5 5)) (by rw [t]; positivity : 0 ≤ thin 5 5 / honest 5 5 ^ 2)
    rw [bound] at c
    have := edge_eq
    push_cast at c
    linarith
  set θ := 5 * √(2 * thin 5 5) + thin 5 5 / honest 5 5 ^ 2 * (7 * honest 5 5) with hθ
  have z : centred (h + 8 * θ) = h + 8 * θ := centred_small (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩)
  have y : |h + 8 * θ| = h + 8 * θ := abs_of_pos (by linarith [hh.1])
  simp only [z, y]
  refine ⟨by rw [bound, y, min_eq_right (by linarith [hh.1])], by linarith [hh.1, edge_eq], ?_, ?_⟩
  · simp only [fS, margin]; norm_num; linarith [hh.1]
  · rintro ς (rfl | rfl) <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The bound on misses is over 86% at 67 of 100 with one party out, and it is void at 19 of 55. -/
theorem other_sizes : 86 < 100 * share 67 99 ∧ 100 < 100 * share 19 55 := by
  have a := of_between (T := 67) (V := 99) (lo := 86) (hi := 87) (by decide +kernel)
  have b := of_between (T := 19) (V := 55) (lo := 100) (hi := 140) (by decide +kernel)
  push_cast at a b
  exact ⟨a.1, b.1⟩

end Graupel.Masked.Judge.Witness
