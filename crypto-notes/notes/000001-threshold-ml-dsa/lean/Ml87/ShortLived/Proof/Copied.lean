import Ml87.ShortLived.Statement.Bound
import Ml87.Common.HintMlwe.Proof.Kernel
import Ml87.Common.Tools.GaussVec
import Ml87.Common.Ladder.Proof.Wide
-- A copy of `ShortLived.Proof.Copied` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The distribution of the share and the hints given a noisy copy, as an integral over the copy -/
noncomputable section
namespace ShortLived
open Common Common.Ladder Classical Finset Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

section Countable
variable {E β : Type} [MeasurableSpace E] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
theorem toLaw_apply [Inhabited β] (μ : Measure β) [h : IsProbabilityMeasure μ] (x : β) : toLaw μ x = μ {x} := by
  unfold toLaw; rw [dif_pos h, Measure.toPMF_apply]
/-- A family of measures on a countable type is measurable if the mass of each point is. -/
theorem measurable_of_points (f : E → Measure β) (h : ∀ x, Measurable fun e => f e {x}) : Measurable f := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp_rw [← Measure.tsum_indicator_apply_singleton _ t ht]
  refine Measurable.tsum fun z => ?_
  by_cases hz : z ∈ t
  · simpa only [Set.indicator_of_mem hz] using h z
  · simp only [Set.indicator_of_notMem hz]; exact measurable_const
omit [MeasurableSingletonClass β] [Countable β] in
theorem isProbabilityMeasure_bind (μ : Measure E) [IsProbabilityMeasure μ] {f : E → Measure β} (hf : Measurable f)
    (h : ∀ e, IsProbabilityMeasure (f e)) : IsProbabilityMeasure (μ.bind f) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ hf.aemeasurable]; simp only [measure_univ, lintegral_const, one_mul]⟩
end Countable

/-! ## The hints given the copy -/
section Hints
variable (m : ℕ) (ω B : ℝ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ)
instance (e : Vec m ℝ) : IsProbabilityMeasure (hintMeasure m ω B cs e) :=
  isProbabilityMeasure_bind _ (Gauss.RR 2).measurable fun u => (Gauss.isMarkovKernel_RR two_pos).isProbabilityMeasure u
theorem hintMeasure_apply (e : Vec m ℝ) (z : Fin n × Fin (m * 256) → ℤ) : hintMeasure m ω B cs e {z} =
    ∫⁻ u, Gauss.RR 2 u {z} ∂multivariateGaussian (WithLp.toLp 2 (stack m cs *ᵥ e))
      (ω • (1 - B⁻¹ • (stack m cs * (stack m cs)ᵀ))) :=
  Measure.bind_apply (measurableSet_singleton z) (Gauss.RR 2).measurable.aemeasurable
theorem measurable_hintMeasure_apply (z : Fin n × Fin (m * 256) → ℤ) :
    Measurable fun e : Vec m ℝ => hintMeasure m ω B cs e {z} := by
  simp only [hintMeasure_apply]
  have hm : Measurable fun e : Vec m ℝ =>
      (WithLp.toLp 2 (stack m cs *ᵥ e) : EuclideanSpace ℝ (Fin n × Fin (m * 256))) :=
    ((PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const continuous_id)).measurable
  exact (HintMlwe.measurable_lintegral_normal _ _ ((Gauss.RR 2).measurable_coe (measurableSet_singleton z))).comp hm
end Hints

/-! ## The share given the copy -/
section Given
variable {a1 a2 : ℝ}
theorem measurable_indep₂ {p1 p2 : ℝ → PMF ℤ} (h1 : ∀ x, Measurable fun u => p1 u x) (h2 : ∀ x, Measurable fun u => p2 u x)
    (x : Pair) : Measurable fun u : Vec 7 ℝ × Vec 8 ℝ => indep₂ (fun i => p1 (u.1 i)) (fun i => p2 (u.2 i)) x := by
  simp only [Gauss.indep₂_apply]
  exact (Finset.measurable_prod _ fun i _ => (h1 _).comp ((measurable_pi_apply i).comp measurable_fst)).mul
    (Finset.measurable_prod _ fun i _ => (h2 _).comp ((measurable_pi_apply i).comp measurable_snd))
theorem measurable_gaussAt (a1 a2 : ℝ) (x : Pair) : Measurable fun u => gaussAt a1 a2 u x :=
  measurable_indep₂ (HintMlwe.measurable_gauss a1) (HintMlwe.measurable_gauss a2) x
theorem measurable_rest {a : ℝ} (ha : a ≠ 0) (y : ℤ) : Measurable fun u => rest a u y := by
  have hb : ∀ x, Measurable fun u => below 5 (gauss a u) x := fun x =>
    ((Measurable.tsum fun _ => HintMlwe.measurable_gauss a _).div
      (Measurable.tsum fun _ => HintMlwe.measurable_gauss a _)).ennreal_toReal
  have e : ∀ u, rest a u y = .ofReal (below 5 (gauss a u) (y - (2 : ℕ)) - below 5 (gauss a u) (y - (2 : ℕ) - 1)) := fun u =>
    have hc := classMass_gauss_ne_zero ha u (2 * 2 + 1)
    quotient_apply hc ((logConcave_gauss ha u).below_mono hc) y
  simp only [e]
  exact ((hb _).sub (hb _)).ennreal_ofReal
theorem measurable_restAt (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) (x : Pair) : Measurable fun u => restAt a1 a2 u x :=
  measurable_indep₂ (measurable_rest h1) (measurable_rest h2) x
end Given

/-! ## The joint distribution -/
variable (W : Widths) (B : ℝ) (given : Vec 7 ℝ × Vec 8 ℝ → PMF Pair) {n : ℕ} (cs : Fin n → Fin 256 → ℤ)
instance (m : ℕ) (a : ℝ) : IsProbabilityMeasure (normal m a) := by unfold normal; infer_instance
theorem measurable_copyMap : Measurable fun x : Pair × Vec 7 ℝ × Vec 8 ℝ =>
    ((fun i => (x.1.1 i : ℝ) + x.2.1 i, fun i => (x.1.2 i : ℝ) + x.2.2 i) : Vec 7 ℝ × Vec 8 ℝ) := by
  have c : Measurable fun z : ℤ => (z : ℝ) := measurable_of_countable _
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_)
  · exact (c.comp ((measurable_pi_apply i).comp measurable_fst.fst)).add ((measurable_pi_apply i).comp measurable_snd.fst)
  · exact (c.comp ((measurable_pi_apply i).comp measurable_fst.snd)).add ((measurable_pi_apply i).comp measurable_snd.snd)
instance : IsProbabilityMeasure (copyMeasure W B) := (Measure.isProbabilityMeasure_map_iff measurable_copyMap.aemeasurable).2 inferInstance
/-- The centre of the share's distribution given the copy `e`. -/
def centre (e : Vec 7 ℝ × Vec 8 ℝ) : Vec 7 ℝ × Vec 8 ℝ := (Widths.pull B W.s1 W.y1 • e.1, Widths.pull B W.s2 W.y2 • e.2)
theorem measurable_centre : Measurable (centre W B) := by unfold centre; fun_prop
/-- The mass of the hints `z` given the copy `e`. -/
def hintMass (e : Vec 7 ℝ × Vec 8 ℝ) (z : Fin n → Pair) : ℝ≥0∞ :=
  hintMeasure 7 (Widths.cont W.y1) B cs e.1 {fun i => (z i.1).1 i.2} *
    hintMeasure 8 (Widths.cont W.y2) B cs e.2 {fun i => (z i.1).2 i.2}
theorem measurable_hintMass (z : Fin n → Pair) : Measurable fun e => hintMass W B cs e z :=
  ((measurable_hintMeasure_apply _ _ _ _ _).comp measurable_fst).mul
    ((measurable_hintMeasure_apply _ _ _ _ _).comp measurable_snd)
/-- The measure on the share and the hints given the copy `e`. -/
def givenCopy (e : Vec 7 ℝ × Vec 8 ℝ) : Measure (Pair × (Fin n → Pair)) :=
  ((given (centre W B e)).toMeasure.prod
    ((hintMeasure 7 (Widths.cont W.y1) B cs e.1).prod (hintMeasure 8 (Widths.cont W.y2) B cs e.2))).map
    fun x => (x.1, fun k => (fun i => x.2.1 (k, i), fun i => x.2.2 (k, i)))
instance (e : Vec 7 ℝ × Vec 8 ℝ) : IsProbabilityMeasure (givenCopy W B given cs e) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
theorem givenCopy_apply (e : Vec 7 ℝ × Vec 8 ℝ) (x : Pair × (Fin n → Pair)) :
    givenCopy W B given cs e {x} = given (centre W B e) x.1 * hintMass W B cs e x.2 := by
  unfold givenCopy hintMass
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x),
    ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x.1), ← Measure.prod_prod, ← Measure.prod_prod]
  congr 1
  ext ⟨s, u, v⟩
  obtain ⟨t, z⟩ := x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · subst h; exact ⟨rfl, rfl⟩
  · rw [h.1, h.2]
variable {given} (hg : ∀ x, Measurable fun u => given u x)
include hg
theorem measurable_givenCopy : Measurable (givenCopy W B given cs) := measurable_of_points _ fun x => by
  simp only [givenCopy_apply]
  exact ((hg _).comp (measurable_centre W B)).mul (measurable_hintMass W B cs _)
/-- The mass of `copiedWith` at a share and hints is the mean over the copy of their masses given the copy. -/
theorem copiedWith_apply (x : Pair × (Fin n → Pair)) : copiedWith W B given cs x =
    ∫⁻ e, given (centre W B e) x.1 * hintMass W B cs e x.2 ∂copyMeasure W B := by
  have := isProbabilityMeasure_bind (copyMeasure W B) (measurable_givenCopy W B cs hg) fun _ => inferInstance
  refine (toLaw_apply ((copyMeasure W B).bind (givenCopy W B given cs)) x).trans ?_
  rw [Measure.bind_apply (measurableSet_singleton x) (measurable_givenCopy W B cs hg).aemeasurable]
  simp only [givenCopy_apply]
end ShortLived
