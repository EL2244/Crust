import Mathlib.Probability.ProductMeasure
/-! # Functions of disjoint coordinates are independent -/
noncomputable section
namespace Refine.Glaze.Play.Cells
open Classical Function MeasureTheory
open scoped ENNReal

section
variable {ι : Type} {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (D : Set ι)
def mix (p : ((i : ι) → X i) × ((i : ι) → X i)) (i : ι) : X i := if i ∈ D then p.1 i else p.2 i
theorem measurable_mix : Measurable (mix (X := X) D) := Measurable.of_eval fun i => by
  unfold mix
  split
  exacts [(measurable_pi_apply i).comp measurable_fst, (measurable_pi_apply i).comp measurable_snd]
theorem map_mix : ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).map (mix D) = Measure.infinitePi μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have e : mix D ⁻¹' Set.pi s t = Set.pi (s.filter (· ∈ D)) t ×ˢ Set.pi (s.filter (· ∉ D)) t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter, mix]
    refine ⟨fun h => ⟨fun i hi => by simpa [hi.2] using h i hi.1, fun i hi => by simpa [hi.2] using h i hi.1⟩, fun h i hi => ?_⟩
    split
    exacts [h.1 i ⟨hi, ‹_›⟩, h.2 i ⟨hi, ‹_›⟩]
  rw [Measure.map_apply (measurable_mix D) (MeasurableSet.pi s.countable_toSet fun i _ => ht i), e, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ => ht i, Measure.infinitePi_pi _ fun i _ => ht i, Finset.prod_filter_mul_prod_filter_not]
theorem lintegral_apart {a b : ((i : ι) → X i) → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (la : ∀ f f', (∀ i ∈ D, f i = f' i) → a f = a f') (lb : ∀ f f', (∀ i ∉ D, f i = f' i) → b f = b f') :
    ∫⁻ f, a f * b f ∂Measure.infinitePi μ = (∫⁻ f, a f ∂Measure.infinitePi μ) * ∫⁻ f, b f ∂Measure.infinitePi μ := by
  conv_lhs => rw [← map_mix μ D]
  rw [lintegral_map (ha.fun_mul hb) (measurable_mix D), ← lintegral_prod_mul ha.aemeasurable hb.aemeasurable]
  exact lintegral_congr fun p => by rw [la (mix D p) p.1 fun i hi => if_pos hi, lb (mix D p) p.2 fun i hi => if_neg hi]
end

variable {ι κ : Type} {X : ι → Type} {W : κ → Type} [∀ i, MeasurableSpace (X i)] [∀ k, MeasurableSpace (W k)]
  (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (ν : (k : κ) → Measure (W k)) [∀ k, IsProbabilityMeasure (ν k)]
/-- The function reads the coordinates in D and E alone. -/
def Reads {β : Type} (D : Set ι) (E : Set κ) (φ : ((i : ι) → X i) × ((k : κ) → W k) → β) : Prop :=
  ∀ p p', (∀ i ∈ D, p.1 i = p'.1 i) → (∀ k ∈ E, p.2 k = p'.2 k) → φ p = φ p'
theorem inter_apart {D E} {A B : Set (((i : ι) → X i) × ((k : κ) → W k))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (la : Reads D E (· ∈ A)) (lb : Reads Dᶜ Eᶜ (· ∈ B)) : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) (A ∩ B) =
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) A * ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) B := by
  have one (h) : Measure.infinitePi ν (Prod.mk h ⁻¹' (A ∩ B)) = Measure.infinitePi ν (Prod.mk h ⁻¹' A) * Measure.infinitePi ν (Prod.mk h ⁻¹' B) := by
    have mA := measurable_prodMk_left (x := h) hA
    have mB := measurable_prodMk_left (x := h) hB
    rw [Set.preimage_inter, ← lintegral_indicator_one (mA.inter mB), ← lintegral_indicator_one mA, ← lintegral_indicator_one mB,
      ← lintegral_apart ν E (measurable_one.indicator mA) (measurable_one.indicator mB)
        (fun f f' e => by simp only [Set.indicator, Set.mem_preimage, la (h, f) (h, f') (fun _ _ => rfl) e]; rfl)
        fun f f' e => by simp only [Set.indicator, Set.mem_preimage, lb (h, f) (h, f') (fun _ _ => rfl) e]; rfl]
    exact lintegral_congr fun g => by rw [Set.inter_indicator_one]; rfl
  rw [Measure.prod_apply (hA.inter hB), Measure.prod_apply hA, Measure.prod_apply hB, lintegral_congr one]
  refine lintegral_apart μ D (measurable_measure_prodMk_left hA) (measurable_measure_prodMk_left hB) (fun f f' e => ?_) fun f f' e => ?_
  · exact congrArg _ (Set.ext fun g => (la (f, g) (f', g) e fun _ _ => rfl).to_iff)
  · exact congrArg _ (Set.ext fun g => (lb (f, g) (f', g) e fun _ _ => rfl).to_iff)
theorem map_cells {C : Type} {U : C → Type} [∀ c, MeasurableSpace (U c)] (l : (c : C) → Measure (U c)) [∀ c, IsProbabilityMeasure (l c)]
    (Φ : (c : C) → ((i : ι) → X i) × ((k : κ) → W k) → U c) (m : ∀ c, Measurable (Φ c)) (D : C → Set ι) (E : C → Set κ)
    (r : ∀ c, Reads (D c) (E c) (Φ c)) (ap : ∀ c d, c ≠ d → Disjoint (D c) (D d) ∧ Disjoint (E c) (E d))
    (law : ∀ c, ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (Φ c) = l c) :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p c => Φ c p) = Measure.infinitePi l := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have M : Measurable fun p c => Φ c p := Measurable.of_eval m
  have box (s : Finset C) : MeasurableSet (Set.pi (s : Set C) t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply M (box s)]
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have e : (fun p c => Φ c p) ⁻¹' Set.pi (insert c s : Finset C) t = Φ c ⁻¹' t c ∩ (fun p c => Φ c p) ⁻¹' Set.pi s t := by
      ext p; simp
    rw [e, inter_apart μ ν (D := D c) (E := E c) (m c (ht c)) (M (box s)), ih, Finset.prod_insert hc, ← law c, Measure.map_apply (m c) (ht c)]
    · exact fun p p' a b => by simp only [Set.mem_preimage, r c p p' a b]
    · intro p p' a b
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      refine propext (forall₂_congr fun d hd => ?_)
      have n : c ≠ d := fun x => hc (x ▸ hd)
      rw [r d p p' (fun i hi => a i fun x => Set.disjoint_left.1 (ap c d n).1 x hi) fun k hk => b k fun x => Set.disjoint_left.1 (ap c d n).2 x hk]

end Refine.Glaze.Play.Cells
