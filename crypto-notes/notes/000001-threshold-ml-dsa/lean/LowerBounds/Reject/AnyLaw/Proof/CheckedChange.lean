import LowerBounds.Reject.AnyLaw.Statement
/-! # Means over states as integrals over responses and key parts -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Joint
open MeasureTheory Function Set
open scoped ENNReal NNReal

variable {X U G : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace G] {T : ℕ}

/-- The integral of a product against a product of σ-finite measures. -/
theorem lintegral_pi : ∀ {T : ℕ} (μ : Fin T → Measure X) [∀ i, SigmaFinite (μ i)] (f : Fin T → X → ℝ≥0∞),
    (∀ i, Measurable (f i)) → ∫⁻ t, ∏ i, f i (t i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i
  | 0, μ, _, f, _ => by simp
  | T + 1, μ, _, f, hf => by
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
      Fin.prod_univ_succ, ← lintegral_pi (fun i => μ i.succ) _ fun i => hf i.succ, ← lintegral_prod_mul (hf 0).aemeasurable
        (Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable]
    refine lintegral_congr fun x => ?_
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]

/-- A product of measures with densities has the product of the densities. -/
theorem pi_withDensity (μ : Fin T → Measure X) [∀ i, SigmaFinite (μ i)] {f : Fin T → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) = (Measure.pi μ).withDensity fun y => ∏ i, f i (y i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ y : Fin T → X, (univ.pi s).indicator (fun y => ∏ i, f i (y i)) y = ∏ i, (s i).indicator (f i) (y i) :=
    fun y => by
      by_cases hy : y ∈ univ.pi s
      · rw [indicator_of_mem hy]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hy i trivial) _).symm
      · rw [indicator_of_notMem hy]
        obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := by simpa using hy
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
  simp_rw [h1]
  rw [lintegral_pi μ _ fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- One factor of a product of probability measures gives way to a σ-finite measure. -/
theorem lintegral_update (μ : Fin T → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (j : Fin T) (ν : Measure X)
    [∀ i, SigmaFinite (update μ j ν i)] {f : (Fin T → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi (update μ j ν) = ∫⁻ a, ∫⁻ x, f (update x j a) ∂Measure.pi μ ∂ν := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  have e : ∀ g : (Fin T → X) → ℝ≥0∞,
      lmarginal (update μ j ν) (Finset.univ.erase j) g = lmarginal μ (Finset.univ.erase j) g := fun g => by
    funext x
    unfold lmarginal
    congr 2
    funext i
    exact update_of_ne (Finset.ne_of_mem_erase i.2) _ _
  rw [lintegral_eq_lmarginal_univ x₀, lmarginal_erase _ hf (Finset.mem_univ j), update_self, e]
  refine lintegral_congr fun a => ?_
  have hm : Measurable fun x => f (update x j a) := hf.comp measurable_update_left
  rw [lintegral_eq_lmarginal_univ x₀, lmarginal_erase _ hm (Finset.mem_univ j)]
  have : ∀ b, lmarginal μ (Finset.univ.erase j) (fun x => f (update x j a)) (update x₀ j b) =
      lmarginal μ (Finset.univ.erase j) f (update x₀ j a) := fun b => by
    rw [lmarginal_update_of_notMem hm (Finset.notMem_erase j _), lmarginal_update_of_notMem hf (Finset.notMem_erase j _)]
    simp only [Function.comp_def, update_idem]
  simp [this]

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- An integral over states, as an integral over responses and key parts. -/
theorem lintegral_states (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant] (key : Fin T → Measure U)
    [∀ i, IsProbabilityMeasure (key i)] {g : Fin T → G → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    [∀ i, SigmaFinite (vol.withDensity (g i))] {v : U → G} (hv : Measurable v) {f : (Fin T → U × G) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi (fun i => (key i).prod (vol.withDensity (g i))) =
      ∫⁻ z, ∫⁻ u, (∏ i, g i (z i - v (u i))) * f (fun i => (u i, z i - v (u i))) ∂Measure.pi key
        ∂Measure.pi fun _ => vol := by
  have hd : Measurable fun y : Fin T → G => ∏ i, g i (y i) :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  have hp : Measurable fun (p : (Fin T → G) × (Fin T → U)) (i : Fin T) => p.1 i - v (p.2 i) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).sub
      (hv.comp ((measurable_pi_apply i).comp measurable_snd))
  have hb : Measurable fun (p : (Fin T → G) × (Fin T → U)) (i : Fin T) => (p.2 i, p.1 i - v (p.2 i)) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_pi_apply i).comp hp)
  have h1 : Measurable fun p : (Fin T → G) × (Fin T → U) => ∏ i, g i (p.1 i - v (p.2 i)) := hd.comp hp
  have h2 : Measurable fun p : (Fin T → G) × (Fin T → U) => f (fun i => (p.2 i, p.1 i - v (p.2 i))) := hf.comp hb
  have h3 : Measurable fun (p : (Fin T → U) × (Fin T → G)) (i : Fin T) => (p.1 i, p.2 i) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hz : Measurable fun p : (Fin T → U) × (Fin T → G) => f fun i => (p.1 i, p.2 i) := hf.comp h3
  have e := (measurePreserving_arrowProdEquivProdArrow U G (Fin T) key fun i => vol.withDensity (g i)).lintegral_comp hz
  rw [lintegral_lintegral_swap (f := fun (z : Fin T → G) (u : Fin T → U) =>
    (∏ i, g i (z i - v (u i))) * f (fun i => (u i, z i - v (u i)))) (h1.mul h2).aemeasurable]
  refine Eq.trans e ?_
  rw [lintegral_prod _ hz.aemeasurable]
  refine lintegral_congr fun u => ?_
  have h4 : Measurable fun y : Fin T → G => f fun i => (u i, y i) := hz.comp measurable_prodMk_left
  rw [pi_withDensity (fun _ => vol) hg]
  refine (lintegral_withDensity_eq_lintegral_mul _ hd h4).trans ?_
  exact (lintegral_sub_right_eq_self (μ := Measure.pi fun _ : Fin T => vol)
    (fun y : Fin T → G => (∏ i, g i (y i)) * f fun i => (u i, y i)) fun i => v (u i)).symm

end LowerBounds.Reject.AnyLaw.Joint
