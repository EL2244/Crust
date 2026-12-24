import LowerBounds.Reject.AnyLaw.Statement
import LowerBounds.Reject.Gauss.Proof.Point
/-! # Distributions that read the data

Means, products, conditioning and essential suprema over a measurable family of probability distributions are
measurable in the data. The bound on a mean against a weighted mean holds for densities averaged over other states. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Free
open MeasureTheory ProbabilityTheory Real Set Function
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

variable {D A X : Type} [MeasurableSpace D] [MeasurableSpace A] [MeasurableSpace X]

theorem measurable_mean {ν : D → Measure X} (hν : Measurable ν) (hp : ∀ d, IsProbabilityMeasure (ν d)) {r : A → D}
    (hr : Measurable r) {f : A × X → ℝ≥0∞} (hf : Measurable f) : Measurable fun a => ∫⁻ x, f (a, x) ∂ν (r a) := by
  let κ : Kernel A X := ⟨fun a => ν (r a), hν.comp hr⟩
  have : IsMarkovKernel κ := ⟨fun a => hp (r a)⟩
  exact hf.lintegral_kernel_prod_right' (κ := κ)

theorem measurable_chance {ν : D → Measure X} (hν : Measurable ν) (hp : ∀ d, IsProbabilityMeasure (ν d))
    {B : D → Set X} (hB : MeasurableSet {p : D × X | p.2 ∈ B p.1}) : Measurable fun d => ν d (B d) := by
  let κ : Kernel D X := ⟨ν, hν⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hB

theorem measurable_pi {ι : Type} [Fintype ι] {ν : ι → D → Measure X} (hν : ∀ i, Measurable (ν i))
    (hp : ∀ i d, IsProbabilityMeasure (ν i d)) : Measurable fun d => Measure.pi fun i => ν i d := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hs i (mem_univ i))).comp (hν i)

theorem measurable_cond {ν : D → Measure X} (hν : Measurable ν) (hp : ∀ d, IsProbabilityMeasure (ν d))
    {B : D → Set X} (hB : MeasurableSet {p : D × X | p.2 ∈ B p.1}) : Measurable fun d => (ν d)[|B d] := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [cond_apply' hs]
  exact (measurable_chance hν hp hB).inv.mul
    (measurable_chance hν hp (B := fun d => B d ∩ s) (hB.inter (measurable_snd hs)))

theorem measurable_essSup {ν : D → Measure X} (hν : Measurable ν) (hp : ∀ d, IsProbabilityMeasure (ν d))
    {q : D → X → ℝ≥0∞} (hq : Measurable (uncurry q)) : Measurable fun d => essSup (q d) (ν d) := by
  refine measurable_of_Iic fun t => ?_
  have h : Measurable fun d => ν d {s | t < q d s} :=
    measurable_chance hν hp (B := fun d => {s | t < q d s}) (measurableSet_lt measurable_const hq)
  have e : (fun d => essSup (q d) (ν d)) ⁻¹' Iic t = (fun d => ν d {s | t < q d s}) ⁻¹' {0} := by
    ext d
    simp only [mem_preimage, mem_Iic, mem_singleton_iff]
    constructor
    · intro h1
      have := (ENNReal.ae_le_essSup (μ := ν d) (q d)).mono fun s hs => hs.trans h1
      simpa only [ae_iff, not_le] using this
    · intro h1
      exact essSup_le_of_ae_le t (by simpa only [Filter.EventuallyLE, ae_iff, not_le] using h1)
  rw [e]
  exact h (measurableSet_singleton _)

/-- The bound on a mean against a weighted mean, for numbers whose roots lie within the root of an error. -/
theorem mean_le_of_roots (h1 : WeightedMean) {U : Type} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {F e : U → ℝ≥0∞} {w : U → ℝ≥0} (G : ℝ≥0∞) {δ x : ℝ} (hF : Measurable F) (hfin : ∀ u, F u ≠ ∞) (hδ : 0 < δ)
    (hw : Weight μ δ w) (hx : 0 < x) (hx1 : x < 1)
    (a1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (a2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ)) :
    ∫⁻ u, F u ∂μ ≤ ENNReal.ofReal (1 / (1 - x)) * ∫⁻ u, w u * F u ∂μ +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * ∫⁻ u, e u ∂μ := by
  have root : ∀ {a : ℝ≥0∞}, a ≠ ∞ → a ^ (1 / 2 : ℝ) ≠ ∞ := fun h => ENNReal.rpow_ne_top_of_nonneg (by norm_num) h
  rcases eq_or_ne G ∞ with rfl | hG
  · have he : ∀ u, e u = ∞ := fun u => by
      by_contra h
      have := a2 u
      rw [ENNReal.top_rpow_of_pos (by norm_num), top_le_iff] at this
      exact ENNReal.add_ne_top.2 ⟨root (hfin u), root h⟩ this
    have hc : ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    simp only [he, lintegral_const, measure_univ, mul_one, ENNReal.mul_top hc, add_top, le_top]
  have main := h1 U μ (fun u => (F u).toNNReal) w G.toNNReal δ x hF.ennreal_toNNReal hδ hw hx hx1
  simp only [ENNReal.coe_toNNReal (hfin _)] at main
  refine main.trans (add_le_add_right (mul_le_mul_right (lintegral_mono fun u => ?_) _) _)
  rcases eq_or_ne (e u) ∞ with h | h
  · rw [h]; exact le_top
  have b1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨root hG, root h⟩) (a1 u)
  have b2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨root (hfin u), root h⟩) (a2 u)
  rw [ENNReal.toReal_add (root hG) (root h)] at b1
  rw [ENNReal.toReal_add (root (hfin u)) (root h)] at b2
  simp only [← ENNReal.toReal_rpow, ← sqrt_eq_rpow] at b1 b2
  refine (ENNReal.ofReal_le_iff_le_toReal h).2 ?_
  change (√(F u).toReal - √G.toReal) ^ 2 ≤ _
  rw [← sq_sqrt (e u).toReal_nonneg]
  exact sq_le_sq' (by linarith) (by linarith)

end LowerBounds.Reject.AnyLaw.Free
