import Graupel.Proof.Gauss.Lemmas.MoulinTrackedBridgeGen

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Mldsa.MoulinTracked.Gen

lemma meas_comp_cr {H X B β : Type} [MeasurableSpace H] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace B] [MeasurableSpace β] {r : H → X} (hr : Measurable r)
    (hrc : (Set.range r).Countable) {g : H → B} (hg : Measurable g) {φ : X → B → β}
    (hφ : ∀ x, Measurable (φ x)) : Measurable fun h => φ (r h) (g h) := by
  intro U hU
  have e : (fun h => φ (r h) (g h)) ⁻¹' U = ⋃ x ∈ Set.range r, (r ⁻¹' {x} ∩ g ⁻¹' (φ x ⁻¹' U)) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_range, exists_prop]
    constructor
    · intro hh; exact ⟨r h, ⟨h, rfl⟩, rfl, hh⟩
    · rintro ⟨x, _, hx, hh⟩; rw [hx]; exact hh
  rw [e]
  exact MeasurableSet.biUnion hrc fun x _ => (hr MeasurableSet.of_discrete).inter (hg (hφ x hU))

lemma toMeasure_eq_sum {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] (p : PMF X) :
    p.toMeasure = Measure.sum fun y => p y • Measure.dirac y := by
  classical
  ext s hs
  rw [PMF.toMeasure_apply p hs, Measure.sum_apply _ hs]
  refine tsum_congr fun y => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, Set.indicator_apply,
    Set.indicator_apply]
  split_ifs <;> simp

lemma pmf_lintegral {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] (p : PMF X)
    (g : X → ℝ≥0∞) : ∫⁻ y, g y ∂p.toMeasure = ∑' y, p y * g y := by
  rw [toMeasure_eq_sum, lintegral_sum_measure]
  refine tsum_congr fun y => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma measurable_first {A M : Type} [MeasurableSpace A] [MeasurableSpace M] :
    ∀ t, Measurable (first (A := A) (M := M) t)
  | 0 => measurable_id
  | t + 1 => (measurable_first t).comp measurable_fst

lemma resample {n : ℕ} {C : Type} [MeasurableSpace C] (ν : Measure C) [IsProbabilityMeasure ν]
    (i : Fin n) (G : C → (Fin n → C) → ℝ≥0∞)
    (hG : Measurable fun p : C × (Fin n → C) => G p.1 p.2)
    (hdep : ∀ c a a', (∀ j, j ≠ i → a j = a' j) → G c a = G c a') :
    ∫⁻ a, G (a i) a ∂(Measure.pi fun _ => ν) = ∫⁻ a, ∫⁻ c, G c a ∂ν ∂(Measure.pi fun _ => ν) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => C) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i
    set K : C × (Fin m → C) → ℝ≥0∞ := fun p => G p.1 (e.symm p) with hK
    have hKm : Measurable K := hG.comp (measurable_fst.prodMk (e.symm.measurable))
    have hdepK : ∀ c c' r, G c (e.symm (c', r)) = K (c, r) := by
      intro c c' r
      refine hdep c _ _ fun j hj => ?_
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.insertNth_apply_succAbove]
    have he : ∀ a, e.symm (e a) = a := e.symm_apply_apply
    have he1 : ∀ a, (e a).1 = a i := fun a => rfl
    have lhs : ∫⁻ a, G (a i) a ∂(Measure.pi fun _ => ν) = ∫⁻ p, K p ∂(ν.prod (Measure.pi fun _ => ν)) := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      refine lintegral_congr fun a => ?_
      show G (a i) a = G (e a).1 (e.symm (e a))
      rw [he, he1]
    have rhs : ∫⁻ a, ∫⁻ c, G c a ∂ν ∂(Measure.pi fun _ => ν) =
        ∫⁻ p, ∫⁻ c, K (c, p.2) ∂ν ∂(ν.prod (Measure.pi fun _ => ν)) := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      refine lintegral_congr fun a => ?_
      refine lintegral_congr fun c => ?_
      rw [← hdepK c (e a).1 (e a).2]
      simp
    have hm2 : Measurable fun p : C × (Fin m → C) => ∫⁻ c, K (c, p.2) ∂ν :=
      (hKm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).lintegral_prod_right'
    rw [lhs, rhs, lintegral_prod _ hKm.aemeasurable,
      lintegral_prod (fun p : C × (Fin m → C) => ∫⁻ c, K (c, p.2) ∂ν) hm2.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_lintegral_swap (f := fun c r => K (c, r)) hKm.aemeasurable

end Mldsa.MoulinTracked.Gen
