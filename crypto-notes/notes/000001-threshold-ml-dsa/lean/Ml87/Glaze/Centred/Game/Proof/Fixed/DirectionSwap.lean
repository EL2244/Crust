import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
-- A copy of `Glaze.Centred.Game.Proof.Fixed.DirectionSwap` at the constants of ML-DSA-87.
/-! # Moving one family of cells onto another -/
noncomputable section
namespace Glaze.Game.Fixed.Dir
open MeasureTheory Set
open scoped ENNReal
variable {X ι : Type} [MeasurableSpace X] (μ : Measure X)

/-- The map sends the measure on `A` to within the factor `k` of the measure on `C`, both ways. -/
def Carries (k : ℝ≥0∞) (Φ : X → X) (A C : Set X) : Prop :=
  ∀ E, MeasurableSet E → k * μ (C ∩ E) ≤ μ (A ∩ Φ ⁻¹' E) ∧ k * μ (A ∩ Φ ⁻¹' E) ≤ μ (C ∩ E)

theorem swap (hs : Swaps) (T : X ≃ᵐ X) {A C : Set X} (hA : MeasurableSet A) (hC : MeasurableSet C) (AC : T '' A ⊆ C)
    (CA : T '' C ⊆ A) {k : ℝ≥0∞} (hk : k ≤ 1)
    (hT : ∀ E, MeasurableSet E → E ⊆ A ∪ C → k * μ E ≤ μ (T '' E) ∧ μ (T '' E) ≤ μ E) :
    ∃ Φ : X → X, Measurable Φ ∧ (∀ x ∈ A, Φ x ∈ C ∧ (Φ x = T x ∨ T (Φ x) = x)) ∧ Carries μ k Φ A C := by
  classical
  obtain ⟨A₁, C₂, m₁, m₂, eA, dA, eC, dC⟩ := hs X T A C hA hC AC CA
  have sA : A₁ ⊆ A := eA ▸ subset_union_left
  have sC : C₂ ⊆ C := eC ▸ subset_union_right
  refine ⟨A₁.piecewise T T.symm, Measurable.piecewise m₁ T.measurable T.symm.measurable, fun x hx => ?_, fun E hE => ?_⟩
  · by_cases h : x ∈ A₁
    · rw [piecewise_eq_of_mem _ _ _ h]; exact ⟨AC ⟨x, hx, rfl⟩, .inl rfl⟩
    · rw [piecewise_eq_of_notMem _ _ _ h]
      obtain ⟨y, hy, rfl⟩ := (eA ▸ hx : x ∈ A₁ ∪ T '' C₂).resolve_left h
      exact ⟨by simpa using sC hy, .inr (by simp)⟩
  · have m₃ : MeasurableSet (A₁ ∩ T ⁻¹' E) := m₁.inter (T.measurable hE)
    have m₄ : MeasurableSet (C₂ ∩ E) := m₂.inter hE
    have e₁ : A ∩ A₁.piecewise T T.symm ⁻¹' E = (A₁ ∩ T ⁻¹' E) ∪ T '' (C₂ ∩ E) := by
      ext x
      by_cases h : x ∈ A₁
      · have : x ∉ T '' (C₂ ∩ E) := fun c => disjoint_left.1 dA h (image_mono inter_subset_left c)
        simp only [mem_inter_iff, mem_preimage, piecewise_eq_of_mem _ _ _ h, mem_union, sA h, h, this, true_and, or_false]
      · simp only [mem_inter_iff, mem_preimage, piecewise_eq_of_notMem _ _ _ h, mem_union, h, false_and, false_or]
        constructor
        · rintro ⟨hx, hx'⟩
          obtain ⟨y, hy, rfl⟩ := (eA ▸ hx : x ∈ A₁ ∪ T '' C₂).resolve_left h
          exact ⟨y, ⟨hy, by simpa using hx'⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
          exact ⟨CA ⟨y, sC hy, rfl⟩, by simpa using hy'⟩
    have e₂ : C ∩ E = T '' (A₁ ∩ T ⁻¹' E) ∪ (C₂ ∩ E) := by
      rw [image_inter_preimage, ← union_inter_distrib_right, ← eC]
    have d₁ : Disjoint (A₁ ∩ T ⁻¹' E) (T '' (C₂ ∩ E)) := dA.mono inter_subset_left (image_mono inter_subset_left)
    have d₂ : Disjoint (T '' (A₁ ∩ T ⁻¹' E)) (C₂ ∩ E) := dC.mono (image_mono inter_subset_left) inter_subset_left
    obtain ⟨a₁, a₂⟩ := hT _ m₃ (inter_subset_left.trans (sA.trans subset_union_left))
    obtain ⟨c₁, c₂⟩ := hT _ m₄ (inter_subset_left.trans (sC.trans subset_union_right))
    rw [e₁, e₂, measure_union d₁ (T.measurableEmbedding.measurableSet_image.2 m₄), measure_union d₂ m₄, mul_add, mul_add]
    exact ⟨add_le_add ((mul_le_of_le_one_left' hk).trans a₂) c₁, add_le_add a₁ ((mul_le_of_le_one_left' hk).trans c₂)⟩

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
theorem sum_cells {α : X → ι} (hα : Measurable α) {G : Set X} (hG : MeasurableSet G) : ∑' i, μ (α ⁻¹' {i} ∩ G) = μ G := by
  rw [← measure_iUnion (fun i j h => disjoint_left.2 fun x a b => h (a.1.symm.trans b.1))
    fun i => (hα (measurableSet_singleton i)).inter hG]
  congr 1; ext x; simp

theorem glue {α β : X → ι} (hα : Measurable α) (hβ : Measurable β) {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    {k : ℝ≥0∞} (Rel : ι → X → X → Prop)
    (h : ∀ i, ∃ Φ : X → X, Measurable Φ ∧ (∀ x ∈ α ⁻¹' {i} ∩ U, Rel i x (Φ x)) ∧ Carries μ k Φ (α ⁻¹' {i} ∩ U) (β ⁻¹' {i} ∩ V)) :
    ∃ Ψ : X → X, Measurable Ψ ∧ (∀ x ∈ U, Rel (α x) x (Ψ x)) ∧ Carries μ k Ψ U V := by
  choose Φ m r c using h
  have mΨ : Measurable fun x => Φ (α x) x :=
    (measurable_from_prod_countable_right (f := fun p : ι × X => Φ p.1 p.2) m).comp (hα.prodMk measurable_id)
  refine ⟨_, mΨ, fun x hx => r _ x ⟨rfl, hx⟩, fun E hE => ?_⟩
  have e (i) : α ⁻¹' {i} ∩ (U ∩ (fun x => Φ (α x) x) ⁻¹' E) = α ⁻¹' {i} ∩ U ∩ Φ i ⁻¹' E := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_assoc]
    exact and_congr_right fun h => by rw [h]
  rw [← sum_cells μ hβ (hV.inter hE), ← sum_cells μ hα (hU.inter (mΨ hE)), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  simp only [e, ← inter_assoc]
  exact ⟨ENNReal.tsum_le_tsum fun i => (c i E hE).1, ENNReal.tsum_le_tsum fun i => (c i E hE).2⟩

end Glaze.Game.Fixed.Dir
