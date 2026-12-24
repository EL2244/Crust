import LowerBounds.Reject.AnyLaw.Statement
/-! # Products of measures with densities -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Pi
open MeasureTheory Function Finset
open scoped ENNReal

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [MeasurableSpace Y]

/-- The integral of a product of functions of one coordinate each. -/
theorem lintegral_prod_pi (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ a, f i a ∂μ i := by
  have hm : Measurable fun x : ι → X => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have key : ∀ (s : Finset ι) (x : ι → X), lmarginal μ s (fun x => ∏ i, f i (x i)) x =
      (∏ i ∈ s, ∫⁻ a, f i a ∂μ i) * ∏ i ∈ sᶜ, f i (x i) := by
    intro s
    induction s using Finset.induction with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hm hi]
      have e : ∀ a, ∏ k ∈ sᶜ, f k (update x i a k) = f i a * ∏ k ∈ (insert i s)ᶜ, f k (x k) := fun a => by
        rw [compl_insert, ← mul_prod_erase _ _ (mem_compl.2 hi), update_self]
        congr 1
        exact prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
      simp_rw [ih, e]
      rw [lintegral_const_mul _ ((hf i).mul_const _), lintegral_mul_const _ (hf i), prod_insert hi]
      ring
  rcases isEmpty_or_nonempty (ι → X) with h | ⟨⟨x⟩⟩
  · obtain ⟨i⟩ : Nonempty ι := by
      by_contra hi
      rw [not_nonempty_iff] at hi
      exact h.false fun i => hi.elim i
    have : IsEmpty X := ⟨fun a => h.false fun _ => a⟩
    rw [lintegral_of_isEmpty, prod_eq_zero (mem_univ i) (lintegral_of_isEmpty _ _)]
  · rw [lintegral_eq_lmarginal_univ x, key]; simp

/-- A product of measures with densities has the product of the densities. -/
theorem pi_withDensity (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (fin : ∀ i, ∫⁻ a, f i a ∂μ i ≠ ∞) :
    Measure.pi (fun i => (μ i).withDensity (f i)) = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  have := fun i => isFiniteMeasure_withDensity (fin i)
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ i, (μ i).withDensity (f i) (s i) = ∫⁻ a, (s i).indicator (f i) a ∂μ i := fun i => by
    rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]
  simp_rw [e]
  rw [← lintegral_prod_pi μ fun i => (hf i).indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- If each map `r i` carries the weight `a i` to the density `n i`, the tuple of maps carries the products. -/
theorem transfer (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (ν : ι → Measure Y) [∀ i, SigmaFinite (ν i)]
    {r : ι → X → Y} (hr : ∀ i, Measurable (r i)) {a : ι → X → ℝ≥0∞} (ha : ∀ i, Measurable (a i)) {n : ι → Y → ℝ≥0∞}
    (hn : ∀ i, Measurable (n i)) (fin : ∀ i, ∫⁻ x, a i x ∂μ i ≠ ∞)
    (h : ∀ i (g : Y → ℝ≥0∞), Measurable g → ∫⁻ x, a i x * g (r i x) ∂μ i = ∫⁻ y, n i y * g y ∂ν i)
    {g : (ι → Y) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∏ i, a i (x i)) * g (fun i => r i (x i)) ∂Measure.pi μ = ∫⁻ y, (∏ i, n i (y i)) * g y ∂Measure.pi ν := by
  have fin' : ∀ i, ∫⁻ y, n i y ∂ν i ≠ ∞ := fun i => by
    simpa using (h i (fun _ => 1) measurable_const).symm.trans_ne (by simpa using fin i)
  have e : ∀ i, ((μ i).withDensity (a i)).map (r i) = (ν i).withDensity (n i) := fun i => by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [lintegral_map hφ (hr i), lintegral_withDensity_eq_lintegral_mul _ (hn i) hφ]
    exact (lintegral_withDensity_eq_lintegral_mul _ (ha i) (hφ.comp (hr i))).trans (h i φ hφ)
  have := fun i => isFiniteMeasure_withDensity (fin i)
  have hR : Measurable fun (x : ι → X) i => r i (x i) :=
    Measurable.of_eval fun i => (hr i).comp (measurable_pi_apply i)
  have hA : Measurable fun x : ι → X => ∏ i, a i (x i) :=
    Finset.measurable_prod _ fun i _ => (ha i).comp (measurable_pi_apply i)
  have hN : Measurable fun y : ι → Y => ∏ i, n i (y i) :=
    Finset.measurable_prod _ fun i _ => (hn i).comp (measurable_pi_apply i)
  calc _ = ∫⁻ x, g (fun i => r i (x i)) ∂Measure.pi fun i => (μ i).withDensity (a i) := by
        rw [pi_withDensity μ ha fin]
        exact (lintegral_withDensity_eq_lintegral_mul _ hA (hg.comp hR)).symm
    _ = ∫⁻ y, g y ∂Measure.pi fun i => (ν i).withDensity (n i) := by
        rw [← lintegral_map hg hR, Measure.pi_map_pi fun i => (hr i).aemeasurable]
        simp_rw [e]
    _ = _ := by rw [pi_withDensity ν hn fin', lintegral_withDensity_eq_lintegral_mul _ hN hg]; rfl

/-- One coordinate drawn with a density of mass 1 and then replaced leaves the integral as it is. -/
theorem resample [Nonempty X] (ν : ι → Measure X) [∀ i, SigmaFinite (ν i)] (j : ι) {n : X → ℝ≥0∞} (hn : Measurable n)
    (h1 : ∫⁻ a, n a ∂ν j = 1) {Φ : (ι → X) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ y, n (y j) * ∫⁻ z, Φ (update y j z) ∂ν j ∂Measure.pi ν = ∫⁻ y, Φ y ∂Measure.pi ν := by
  obtain ⟨a⟩ := ‹Nonempty X›
  have hm : Measurable fun y : ι → X => n (y j) * ∫⁻ z, Φ (update y j z) ∂ν j :=
    (hn.comp (measurable_pi_apply j)).mul (hΦ.comp measurable_update').lintegral_prod_right'
  rw [lintegral_eq_lmarginal_univ fun _ => a, lintegral_eq_lmarginal_univ fun _ => a,
    lmarginal_erase' _ hm (mem_univ j), lmarginal_erase' _ hΦ (mem_univ j)]
  congr 1
  funext x
  simp only [update_self, update_idem]
  rw [lintegral_mul_const _ hn, h1, one_mul]

end LowerBounds.Reject.AnyLaw.Pi
