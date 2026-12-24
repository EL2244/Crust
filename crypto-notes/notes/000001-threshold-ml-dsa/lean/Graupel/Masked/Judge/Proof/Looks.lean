import Graupel.Masked.Judge.Proof.Shift
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
/-! # Theorem 1: the likelihood ratio of a shifted dither -/
noncomputable section
namespace Graupel.Masked.Judge
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal

/-- The variance of a deviation. -/
abbrev var (s : ℝ) : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s)

theorem shown_eq {V : Type} [MeasurableSpace V] (J : Test V) (σi a : ℝ) :
    J.shown σi a = (gaussianReal a (var σi)).compProd J.shows := by
  rw [Test.shown, normal, gaussianReal_map_add_const, zero_add]

instance shown_prob {V : Type} [MeasurableSpace V] (J : Test V) (σi a : ℝ) : IsProbabilityMeasure (J.shown σi a) := by
  have := J.markov
  rw [shown_eq]; infer_instance

/-- A shift of the dither tilts the joint law of dither and view. -/
theorem lintegral_shown {V : Type} [MeasurableSpace V] (J : Test V) (σi b : ℝ) {f : ℝ × V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂J.shown σi (b * σi ^ 2) =
      ∫⁻ p, ENNReal.ofReal (exp (b * p.1 - b ^ 2 * σi ^ 2 / 2)) * f p ∂J.shown σi 0 := by
  have := J.markov
  rw [shown_eq, shown_eq, Measure.lintegral_compProd hf, Measure.lintegral_compProd (by fun_prop)]
  refine (lintegral_tilt b (var σi) hf.lintegral_kernel_prod_right').trans (lintegral_congr fun x => ?_)
  exact (lintegral_const_mul _ (hf.comp measurable_prodMk_left)).symm

theorem struck_eq {V : Type} [MeasurableSpace V] (J : Test V) (σi σx a : ℝ) : J.struck σi σx a =
    (∫⁻ p, ∫⁻ y, ENNReal.ofReal (J.strikes (p.2, p.1 + y)) ∂normal 0 σx ∂J.shown σi a).toReal := by
  have m : Measurable fun p : (ℝ × V) × ℝ => J.strikes (p.1.2, p.1.1 + p.2) := J.measurable.comp (by fun_prop)
  rw [Test.struck, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => J.nonneg _) m.aestronglyMeasurable,
    lintegral_prod _ m.ennreal_ofReal.aemeasurable]

theorem integral_ratio {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {X φ : Ω → ℝ} (hX : Measurable X) (hφ : Measurable φ)
    (h0 : ∀ ω, 0 ≤ φ ω) :
    ∫ ω, exp (X ω) * φ ω ∂P = (∫⁻ ω, ENNReal.ofReal (exp (X ω)) * ENNReal.ofReal (φ ω) ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => mul_nonneg (exp_pos _).le (h0 ω))
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [ENNReal.ofReal_mul (exp_pos _).le]

/-- With no premise, the ratio reads the dither alone. -/
theorem struck_plain {V : Type} [MeasurableSpace V] (J : Test V) (σi σx b : ℝ) : J.struck σi σx (b * σi ^ 2) =
    ∫ p, exp (b * p.1.1 - b ^ 2 * σi ^ 2 / 2) * J.strikes (p.1.2, p.1.1 + p.2) ∂(J.shown σi 0).prod (normal 0 σx) := by
  have m : Measurable fun p : (ℝ × V) × ℝ => J.strikes (p.1.2, p.1.1 + p.2) := J.measurable.comp (by fun_prop)
  have m' := m.ennreal_ofReal
  rw [struck_eq, integral_ratio _ (by fun_prop) m fun _ => J.nonneg _, lintegral_shown _ _ _ m'.lintegral_prod_right',
    lintegral_prod _ (Measurable.aemeasurable (Measurable.fun_mul (by fun_prop) m'))]
  congr 1
  refine lintegral_congr fun p => ?_
  exact (lintegral_const_mul _ (m'.comp measurable_prodMk_left)).symm

theorem shown_fst {V : Type} [MeasurableSpace V] (J : Test V) (σi : ℝ) : (J.shown σi 0).map Prod.fst = normal 0 σi := by
  have := J.markov
  rw [shown_eq]; exact Measure.fst_compProd _ _

theorem normal_scale (c s : ℝ) : (normal 0 s).map (fun x => c * x) = normal 0 (|c| * |s|) := by
  rw [normal, gaussianReal_map_const_mul, normal, mul_zero]
  congr 1; ext; simp [mul_pow]

theorem plain_law {V : Type} [MeasurableSpace V] (J : Test V) (σi σx b : ℝ) :
    ((J.shown σi 0).prod (normal 0 σx)).map (fun p => b * p.1.1) = normal 0 (|b| * |σi|) := by
  have : (fun p : (ℝ × V) × ℝ => b * p.1.1) = (fun x => b * x) ∘ Prod.fst ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_fst_prod,
    measure_univ, one_smul, shown_fst, normal_scale]

theorem draw_tail {V : Type} [MeasurableSpace V] (J : Test V) {σi : ℝ} (σx a : ℝ) (hi : σi ≠ 0) {t : ℝ}
    (h : J.struck σi σx 0 ≤ tail t) : J.struck σi σx a ≤ tail (t - |a| / |σi|) := by
  have e : a = a / σi ^ 2 * σi ^ 2 := by field_simp
  have s : |a / σi ^ 2| * |σi| = |a| / |σi| := by
    rw [abs_div, abs_pow]; have := abs_pos.2 hi; field_simp
  have := neyman_pearson (by fun_prop) (plain_law J σi σx (a / σi ^ 2)) (by positivity)
    (φ := fun p => J.strikes (p.1.2, p.1.1 + p.2)) (J.measurable.comp (by fun_prop)) (fun _ => J.nonneg _) (fun _ => J.le_one _) h
  rw [mul_pow, sq_abs, sq_abs, ← struck_plain, ← e, s] at this
  exact this

theorem draw_holds : ClaimDraw := by
  intro V _ J σ σi σx a ε nh hσ hn h0 h1 hv h
  have n : (0 : ℝ) < nh := by exact_mod_cast hn
  have hi : σi ≠ 0 := fun z => by
    rw [z] at hv; have : 0 < σ ^ 2 / nh := by positivity
    norm_num at hv; linarith
  refine (draw_tail J σx a hi (h.trans (tail_tailInv h0 h1).ge)).trans (tail_anti (sub_le_sub_left ?_ _))
  have : σ ≤ √nh * |σi| := by
    rw [← sqrt_sq_eq_abs, ← sqrt_mul n.le]
    exact le_sqrt_of_sq_le (by rwa [div_le_iff₀' n] at hv)
  rw [div_le_div_iff₀ (abs_pos.2 hi) hσ, mul_assoc]
  exact mul_le_mul_of_nonneg_left this (abs_nonneg a)

theorem never_holds : ClaimNever := by
  intro V _ J σi σx a hi h
  refine le_antisymm (ge_of_tendsto' (tail_top.comp (tendsto_atTop_add_const_right atTop (-(|a| / |σi|)) tendsto_id))
    fun t => draw_tail J σx a hi (h.le.trans (tail_nonneg t))) (integral_nonneg fun _ => J.nonneg _)

/-- A law that a normal law smooths to a normal law is normal. -/
theorem deconvolve (μ : Measure ℝ) [IsProbabilityMeasure μ] {v v0 : ℝ≥0} (h : μ.conv (gaussianReal 0 v0) = gaussianReal 0 v) :
    v0 ≤ v ∧ μ = gaussianReal 0 (v - v0) := by
  have c : ∀ t, charFun μ t = Complex.exp (((v0 - v) * t ^ 2 / 2 : ℝ)) := fun t => by
    have e := congrArg (charFun · t) h
    simp only [charFun_conv, charFun_gaussianReal] at e
    rw [← eq_div_iff (Complex.exp_ne_zero _), ← Complex.exp_sub] at e
    rw [e]; congr 1; push_cast; ring
  have le : v0 ≤ v := by
    have := norm_charFun_le_one (μ := μ) 1
    rw [c, Complex.norm_exp_ofReal, exp_le_one_iff] at this
    have : (v0 : ℝ) ≤ v := by linarith
    exact_mod_cast this
  refine ⟨le, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [c, charFun_gaussianReal, NNReal.coe_sub le]
  congr 1; push_cast; ring

/-- The law of the view. -/
def views {V : Type} [MeasurableSpace V] (J : Test V) (σi : ℝ) : Measure V := (J.shown σi 0).map Prod.snd

instance views_prob {V : Type} [MeasurableSpace V] (J : Test V) (σi : ℝ) : IsProbabilityMeasure (views J σi) :=
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

section
variable {V : Type} [MeasurableSpace V] {J : Test V} {σi σ0 : ℝ} {m : V → ℝ}

theorem joint (hm : Measurable m) (ind : IndepFun (fun p => p.2) (fun p => p.1 - m p.2) (J.shown σi 0))
    (law : (J.shown σi 0).map (fun p => p.1 - m p.2) = normal 0 σ0) :
    (J.shown σi 0).map (fun p => (p.2, p.1 - m p.2)) = (views J σi).prod (normal 0 σ0) := by
  rw [← law]
  exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable (Measurable.aemeasurable (by fun_prop))).1 ind

theorem mean_law (hm : Measurable m) (j : (J.shown σi 0).map (fun p => (p.2, p.1 - m p.2)) = (views J σi).prod (normal 0 σ0)) :
    σ0 ^ 2 ≤ σi ^ 2 ∧ (views J σi).map m = gaussianReal 0 (var σi - var σ0) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := views J σi) hm.aemeasurable).2 inferInstance
  refine deconvolve _ (v0 := var σ0) (v := var σi) ?_
  change Measure.conv _ (normal 0 σ0) = normal 0 σi
  have e : normal 0 σ0 = (normal 0 σ0).map id := Measure.map_id.symm
  rw [← shown_fst J σi, Measure.conv, e, Measure.map_prod_map _ _ hm measurable_id, ← j, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

/-- Under the premise, the ratio reads the mean given the view and the response less this mean. -/
theorem struck_hidden (hm : Measurable m) (j : (J.shown σi 0).map (fun p => (p.2, p.1 - m p.2)) = (views J σi).prod (normal 0 σ0))
    (σx b c : ℝ) (hc : b * σ0 ^ 2 = c * (σ0 ^ 2 + σx ^ 2)) : J.struck σi σx (b * σi ^ 2) =
    ∫ p, exp (b * m p.1 + c * p.2 - (b ^ 2 * (σi ^ 2 - σ0 ^ 2) + c ^ 2 * (σ0 ^ 2 + σx ^ 2)) / 2) * J.strikes (p.1, m p.1 + p.2)
      ∂(views J σi).prod (gaussianReal 0 (var σ0 + var σx)) := by
  have ms := ENNReal.measurable_ofReal.comp J.measurable
  have m1 : Measurable fun p : (ℝ × V) × ℝ => ENNReal.ofReal (J.strikes (p.1.2, p.1.1 + p.2)) := ms.comp (by fun_prop)
  have m2 : Measurable fun p : V × ℝ => J.strikes (p.1, m p.1 + p.2) := J.measurable.comp (by fun_prop)
  have m3 : Measurable fun p : (V × ℝ) × ℝ => ENNReal.ofReal (J.strikes (p.1.1, m p.1.1 + (p.1.2 + p.2))) := ms.comp (by fun_prop)
  have m4 : Measurable fun p : V × ℝ => ENNReal.ofReal (exp (b * (m p.1 + p.2) - b ^ 2 * σi ^ 2 / 2)) *
      ∫⁻ y, ENNReal.ofReal (J.strikes (p.1, m p.1 + (p.2 + y))) ∂normal 0 σx := Measurable.mul (by fun_prop) m3.lintegral_prod_right'
  rw [struck_eq, lintegral_shown _ _ _ m1.lintegral_prod_right', integral_ratio _ (by fun_prop) m2 fun _ => J.nonneg _,
    lintegral_prod _ (Measurable.aemeasurable (Measurable.fun_mul (by fun_prop) m2.ennreal_ofReal))]
  congr 1
  have step := lintegral_map (μ := J.shown σi 0) m4 (g := fun p => (p.2, p.1 - m p.2)) (by fun_prop)
  rw [j, lintegral_prod _ m4.aemeasurable] at step
  simp only [add_sub_cancel, ← add_assoc] at step
  rw [← step]
  refine lintegral_congr fun w => ?_
  have g : Measurable fun u : ℝ => ENNReal.ofReal (J.strikes (w, m w + u)) := ms.comp (by fun_prop)
  have g2 : Measurable fun h : ℝ => ∫⁻ y, ENNReal.ofReal (J.strikes (w, m w + (h + y))) ∂gaussianReal 0 (var σx) :=
    (g.comp measurable_add).lintegral_prod_right'
  have t1 := lintegral_tilt b (var σ0) g2
  have t2 := lintegral_tilt c (var σ0 + var σx) g
  rw [lintegral_sum _ _ _ _ g, add_zero] at t1
  simp only [NNReal.coe_add, NNReal.coe_mk] at t1 t2
  rw [hc, t2] at t1
  have k := congrArg (ENNReal.ofReal (exp (b * m w - b ^ 2 * (σi ^ 2 - σ0 ^ 2) / 2)) * ·) t1
  rw [← lintegral_const_mul _ (Measurable.fun_mul (by fun_prop) g), ← lintegral_const_mul _ (Measurable.fun_mul (by fun_prop) g2)] at k
  simp only [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← add_assoc] at k
  refine Eq.trans (lintegral_congr fun h => ?_) (k.symm.trans (lintegral_congr fun u => ?_))
  · congr 3; ring
  · rw [ENNReal.ofReal_mul (exp_pos _).le]; congr 3; ring

theorem hidden_law (hm : Measurable m) (j : (J.shown σi 0).map (fun p => (p.2, p.1 - m p.2)) = (views J σi).prod (normal 0 σ0))
    (σx b c : ℝ) : ((views J σi).prod (gaussianReal 0 (var σ0 + var σx))).map (fun p => b * m p.1 + c * p.2) =
      normal 0 √(b ^ 2 * (σi ^ 2 - σ0 ^ 2) + c ^ 2 * (σ0 ^ 2 + σx ^ 2)) := by
  obtain ⟨le, law⟩ := mean_law hm j
  have : (fun p : V × ℝ => b * m p.1 + c * p.2) = (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map ((b * ·) ∘ m) (c * ·) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) hm, law, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal, normal]
  congr 1
  · ring
  · ext
    have : var σ0 ≤ var σi := le
    have p : 0 ≤ σi ^ 2 - σ0 ^ 2 := sub_nonneg.2 le
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub this]
    rw [sq_sqrt (by positivity)]

end

/-- The distance between the honest and the shifted law of view and response, in deviations. -/
def gap (σi σ0 σx a : ℝ) : ℝ :=
  √((a / σi ^ 2) ^ 2 * (σi ^ 2 - σ0 ^ 2) + (a / σi ^ 2 * σ0 ^ 2 / (σ0 ^ 2 + σx ^ 2)) ^ 2 * (σ0 ^ 2 + σx ^ 2))

theorem looks_tail {V : Type} [MeasurableSpace V] (J : Test V) {σi σ0 : ℝ} (σx a : ℝ) (h0 : σ0 ≠ 0) (hides : J.Hides σi σ0) {t : ℝ}
    (h : J.struck σi σx 0 ≤ tail t) : σ0 ^ 2 ≤ σi ^ 2 ∧ J.struck σi σx a ≤ tail (t - gap σi σ0 σx a) := by
  obtain ⟨m, hm, ind, law⟩ := hides
  have j := joint hm ind law
  have le := (mean_law hm j).1
  have p0 : 0 < σ0 ^ 2 := by positivity
  have pi : 0 < σi ^ 2 := p0.trans_le le
  have z := struck_hidden hm j σx 0 0 (by ring)
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div, sub_zero, exp_zero, one_mul] at z
  rw [z] at h
  have := neyman_pearson (by fun_prop) (hidden_law hm j σx (a / σi ^ 2) (a / σi ^ 2 * σ0 ^ 2 / (σ0 ^ 2 + σx ^ 2))) (sqrt_nonneg _)
    (φ := fun p => J.strikes (p.1, m p.1 + p.2)) (J.measurable.comp (by fun_prop)) (fun _ => J.nonneg _) (fun _ => J.le_one _) h
  have p : 0 ≤ σi ^ 2 - σ0 ^ 2 := sub_nonneg.2 le
  rw [sq_sqrt (by positivity), ← struck_hidden hm j σx _ _ (by field_simp), div_mul_cancel₀ _ pi.ne'] at this
  exact ⟨le, this⟩

theorem gap_le {σi σ0 σx : ℝ} (a : ℝ) (h0 : σ0 ≠ 0) (hx : σx ≠ 0) (le : σ0 ^ 2 ≤ σi ^ 2) :
    gap σi σ0 σx a ≤ |a| * √(1 / (4 * σ0 ^ 2) + 1 / 4 / σx ^ 2) := by
  have p0 : 0 < σ0 ^ 2 := by positivity
  have px : 0 < σx ^ 2 := by positivity
  have pi : 0 < σi ^ 2 := p0.trans_le le
  rw [← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg a)]
  refine sqrt_le_sqrt ?_
  generalize σ0 ^ 2 = u at *
  generalize σx ^ 2 = x at *
  generalize σi ^ 2 = v at *
  have e : a ^ 2 * (1 / (4 * u) + 1 / 4 / x) - ((a / v) ^ 2 * (v - u) + (a / v * u / (u + x)) ^ 2 * (u + x)) =
      a ^ 2 * (v * (u + x) - 2 * u * x) ^ 2 / (4 * u * x * v ^ 2 * (u + x)) := by field_simp; ring
  have : 0 ≤ a ^ 2 * (v * (u + x) - 2 * u * x) ^ 2 / (4 * u * x * v ^ 2 * (u + x)) := by positivity
  linarith

theorem looks_of {c : ℝ} (hc : 1 / 4 ≤ c) : Looks c := by
  intro V _ J σ σi σ0 σx a ε nh hσ hx hn e0 e1 hides hv h
  have n : (0 : ℝ) < nh := by exact_mod_cast hn
  have p0 : 0 < σ0 ^ 2 := lt_of_lt_of_le (by positivity) hv
  have h0 : σ0 ≠ 0 := fun z => by rw [z] at p0; norm_num at p0
  obtain ⟨le, b⟩ := looks_tail J σx a h0 hides (h.trans (tail_tailInv e0 e1).ge)
  refine b.trans (tail_anti (sub_le_sub_left ((gap_le a h0 hx.ne' le).trans ?_) _))
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add ?_ (by gcongr))) (abs_nonneg a)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀' n] at hv
  linarith

theorem sharp_holds : ClaimSharp := looks_of le_rfl

theorem looks_holds : ClaimLooks := looks_of (by norm_num)

end Graupel.Masked.Judge
