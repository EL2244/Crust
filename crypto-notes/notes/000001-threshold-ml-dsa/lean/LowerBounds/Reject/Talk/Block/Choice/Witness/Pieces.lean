import LowerBounds.Reject.Talk.Block.Choice.Main
import Mathlib.Probability.Distributions.Gaussian.Fernique
/-! # Ways to draw the pieces

Fresh or shared pieces in numbered places, sums of one or two equal parts and scalings of one draw all meet `Pieces`. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Choice
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State)
open scoped ENNReal NNReal

variable {T R n J M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The coins begin with `M` pieces, and attempt `k` takes the piece `use j k` of party `j`. -/
def slots (wd : Fin J → Fin R → ℝ) (sh : Fin J → Fin T → Fin R → ℝ) (use : Fin T → Fin J → Fin M) :
    Plan T R n J ((Fin M → Vec R n) × Ω) :=
  ⟨wd, sh, fun j k p => (update p.2.1 (use j k) p.1, p.2.2)⟩

/-- Independent pieces in numbered places, where each has the distribution of the attempts that take it. -/
theorem in_slots {wd : Fin J → Fin R → ℝ} {sh : Fin J → Fin T → Fin R → ℝ} {use : Fin T → Fin J → Fin M}
    {P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg} (μ : Fin T → Fin M → Measure (Vec R n)) (ν : Fin T → Measure Ω)
    [∀ j m, IsProbabilityMeasure (μ j m)] [∀ j, IsProbabilityMeasure (ν j)]
    (h3 : ∀ j, P.coins j = (Measure.pi (μ j)).prod (ν j))
    (h4 : ∀ j k, μ j (use j k) = (attempt (slots wd sh use) P k).gauss.pieceDist j) : Pieces (slots wd sh use) P := by
  intro j k
  rw [← h4, h3]
  have hm : Measurable fun p : Vec R n × ((Fin M → Vec R n) × Ω) => (update p.2.1 (use j k) p.1, p.2.2) :=
    (measurable_update'.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd
  show MeasurePreserving (fun p : Vec R n × ((Fin M → Vec R n) × Ω) => (update p.2.1 (use j k) p.1, p.2.2)) _ _
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hg : Measurable fun p : Vec R n × ((Fin M → Vec R n) × Ω) => f (update p.2.1 (use j k) p.1, p.2.2) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_prod _ hg.aemeasurable, lintegral_prod _ hf.aemeasurable]
  have a2 : Measurable fun ys : Fin M → Vec R n => ∫⁻ ω, f (ys, ω) ∂ν j := hf.lintegral_prod_right'
  have := Gauss.lintegral_update (μ j) (use j k) (μ j (use j k)) a2
  rw [update_eq_self] at this
  rw [this]
  refine lintegral_congr fun a => ?_
  have hq : Measurable fun q : (Fin M → Vec R n) × Ω => f (update q.1 (use j k) a, q.2) :=
    hg.comp measurable_prodMk_left
  exact lintegral_prod _ hq.aemeasurable

theorem lift_pi {ι X : Type} [Fintype ι] [MeasurableSpace X] (μ : ι → Measure ℝ) (ν : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (f : ι → ℝ × X → X)
    (h : ∀ i, MeasurePreserving (f i) ((μ i).prod (ν i)) (ν i)) :
    MeasurePreserving (fun (p : (ι → ℝ) × (ι → X)) i => f i (p.1 i, p.2 i)) ((Measure.pi μ).prod (Measure.pi ν))
      (Measure.pi ν) :=
  (measurePreserving_pi _ _ h).comp
    ((measurePreserving_arrowProdEquivProdArrow ℝ X ι μ ν).symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ X ι))

theorem drop_part (v : ℝ≥0) : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.2))
    ((gaussianReal 0 v).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))) ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
  (MeasurePreserving.id _).prod measurePreserving_snd

theorem add_part (v : ℝ≥0) :
    MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => ContinuousLinearMap.rotation (π / 4) (p.2.1, p.1 / √2))
    ((gaussianReal 0 (2 * v)).prod ((gaussianReal 0 v).prod (gaussianReal 0 v)))
    ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  have a : MeasurePreserving (fun y : ℝ => y / √2) (gaussianReal 0 (2 * v)) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_div_const]
    congr 1
    · simp
    · ext; simp
  have b : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) (π / 4)) ((gaussianReal 0 v).prod (gaussianReal 0 v))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (by simp) _⟩
  exact (b.comp Measure.measurePreserving_swap).comp (a.prod measurePreserving_fst)

/-- Each party draws two parts of one variance, and each attempt takes the first part or the sum of both. -/
theorem add_or_drop (P : Plain T R n J D (Fin R × Fin n → ℝ × ℝ) Msg) (wd : Fin J → Fin R → ℝ)
    (sh : Fin J → Fin T → Fin R → ℝ) (v : Fin T → Fin R → ℝ≥0) (both : Fin T → Fin J → Bool)
    (hc : ∀ j, P.coins j = Measure.pi fun rk => (gaussianReal 0 (v j rk.1)).prod (gaussianReal 0 (v j rk.1)))
    (hv : ∀ k j r, (sh k j r * wd k r ^ 2).toNNReal = if both j k then 2 * v j r else v j r) :
    ∃ fill, Pieces ⟨wd, sh, fill⟩ P ∧ ∀ j k y ω rk,
      (if both j k then (fill j k (y, ω) rk).1 + (fill j k (y, ω) rk).2 else (fill j k (y, ω) rk).1) = y rk := by
  refine ⟨fun j k p rk => if both j k then ContinuousLinearMap.rotation (π / 4) ((p.2 rk).1, p.1 rk / √2)
    else (p.1 rk, (p.2 rk).2), fun j k => ?_, fun j k y ω rk => ?_⟩
  · rw [hc j]
    show MeasurePreserving _ ((Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (sh k j rk.1 * wd k rk.1 ^ 2).toNNReal).prod _) _
    simp only [hv]
    cases hb : both j k
    · exact lift_pi _ _ (fun _ p => (p.1, p.2.2)) fun rk => drop_part _
    · exact lift_pi _ _ (fun _ p => ContinuousLinearMap.rotation (π / 4) (p.2.1, p.1 / √2)) fun rk => add_part _
  · cases hb : both j k
    · simp [hb]
    · have h2 : (√2 : ℝ) ≠ 0 := by positivity
      simp only [hb, if_true, ContinuousLinearMap.rotation_apply, cos_pi_div_four, sin_pi_div_four, smul_eq_mul]
      field_simp
      ring

/-- Each party draws one standard vector, and each attempt scales it. -/
theorem scaled (P : Plain T R n J D (Vec R n) Msg) (wd : Fin J → Fin R → ℝ) (sh : Fin J → Fin T → Fin R → ℝ)
    (hc : ∀ j, P.coins j = Measure.pi fun _ => gaussianReal 0 1) (hw : ∀ k r, 0 < wd k r) (hs : ∀ k j r, 0 < sh k j r) :
    Pieces ⟨wd, sh, fun j k p rk => p.1 rk / (√(sh k j rk.1) * wd k rk.1)⟩ P := by
  intro j k
  rw [hc j]
  refine lift_pi (fun rk : Fin R × Fin n => gaussianReal 0 (sh k j rk.1 * wd k rk.1 ^ 2).toNNReal) _
    (fun rk p => p.1 / (√(sh k j rk.1) * wd k rk.1)) fun rk => ?_
  have a : MeasurePreserving (fun y : ℝ => y / (√(sh k j rk.1) * wd k rk.1))
      (gaussianReal 0 (sh k j rk.1 * wd k rk.1 ^ 2).toNNReal) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_div_const]
    have h1 := hs k j rk.1
    have h2 := hw k rk.1
    congr 1
    · simp
    · ext
      have h3 : 0 ≤ sh k j rk.1 * wd k rk.1 ^ 2 := by positivity
      simp only [NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal _ h3, mul_pow, Real.sq_sqrt h1.le, NNReal.coe_one]
      field_simp
  exact a.comp measurePreserving_fst


end LowerBounds.Reject.Talk.Block.Choice
