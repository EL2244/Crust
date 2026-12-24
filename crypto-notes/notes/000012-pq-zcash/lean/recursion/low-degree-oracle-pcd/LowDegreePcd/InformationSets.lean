import Mathlib
/-! Information sets B_w, and the pivot sets of the quantum case. -/
set_option linter.unusedSectionVars false
open Finset Classical Module
noncomputable section
namespace LowDegreeOracle.RankRule
variable {F W : Type*} [Field F] [Fintype W] [LinearOrder W]
/-- leading positions of the nonzero vectors of U -/
def lead (U : Submodule F (W → F)) : Finset W :=
  univ.filter fun w => ∃ v ∈ U, v w ≠ 0 ∧ ∀ x < w, v x = 0
theorem lead_mono {U U' : Submodule F (W → F)} (h : U ≤ U') : lead U ⊆ lead U' := fun w hw => by
  obtain ⟨v, a, b⟩ := (mem_filter.1 hw).2
  exact mem_filter.2 ⟨mem_univ _, v, h a, b⟩
theorem lead_meets {U : Submodule F (W → F)} {v} (hv : v ∈ U) (h : v ≠ 0) : ∃ w ∈ lead U, v w ≠ 0 := by
  obtain ⟨w0, h0⟩ := Function.ne_iff.1 h
  obtain ⟨w, hw, m⟩ := exists_min_image (univ.filter fun w => v w ≠ 0) id ⟨w0, by simpa using h0⟩
  have hw' := (mem_filter.1 hw).2
  exact ⟨w, mem_filter.2 ⟨mem_univ _, v, hv, hw', fun x hx => by
    by_contra c; exact absurd (m x (by simpa using c)) (not_le.2 hx)⟩, hw'⟩
theorem lead_card (U : Submodule F (W → F)) : (lead U).card = finrank F U := by
  apply le_antisymm
  · have : ∀ w : lead U, ∃ v ∈ U, v w.1 ≠ 0 ∧ ∀ x < w.1, v x = 0 := fun w => (mem_filter.1 w.2).2
    choose v a b c using this
    have li : LinearIndependent F fun w => (⟨v w, a w⟩ : U) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra ne
      obtain ⟨w0, h0⟩ := not_forall.1 ne
      obtain ⟨w, hw, m⟩ := exists_min_image (univ.filter fun w => g w ≠ 0) id ⟨w0, by simpa using h0⟩
      have e := congrFun (congrArg Subtype.val hg) w.1
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at e
      rw [sum_eq_single w (fun x _ hx => by
        by_cases z : g x = 0
        · simp [z]
        · have : w < x := lt_of_le_of_ne (m x (by simpa using z)) hx.symm
          simp [c x w.1 this]) (by simp)] at e
      exact mul_ne_zero (mem_filter.1 hw).2 (b w) e
    simpa using li.fintype_card_le_finrank
  · let π : U →ₗ[F] (lead U → F) := LinearMap.funLeft F F Subtype.val ∘ₗ U.subtype
    have : Function.Injective π := (injective_iff_map_eq_zero π).2 fun v hv => by
      by_contra ne
      obtain ⟨w, hw, h⟩ := lead_meets v.2 (fun c => ne (Subtype.ext c))
      exact h (congrFun hv ⟨w, hw⟩)
    simpa using LinearMap.finrank_le_finrank_of_injective this
theorem lead_single {U : Submodule F (W → F)} {w} (h : Pi.single w (1:F) ∈ U) : w ∈ lead U :=
  mem_filter.2 ⟨mem_univ _, _, h, by simp, fun x hx => by simp [hx.ne]⟩

def Us (U : Submodule F (W → F)) : ℕ → Submodule F (W → F)
  | 0 => U
  | i+1 => U ⊔ Submodule.span F (((lead (Us U i)).image fun b => (Pi.single b (1:F) : W → F)) : Finset (W → F))
theorem single_mem {U : Submodule F (W → F)} {i b} (h : b ∈ lead (Us U i)) : Pi.single b (1:F) ∈ Us U (i+1) :=
  Submodule.mem_sup_right (Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ h)))
theorem Us_le (U : Submodule F (W → F)) (i) : Us U i ≤ Us U (i+1) := by
  induction i with
  | zero => exact le_sup_left
  | succ i ih => exact sup_le_sup_left (Submodule.span_mono (coe_subset.2 (image_subset_image (lead_mono ih)))) _
theorem B_card (U : Submodule F (W → F)) (i) : (lead (Us U i)).card ≤ (i+1) * finrank F U := by
  induction i with
  | zero => simp [Us, lead_card]
  | succ i ih =>
    rw [lead_card, Us]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    have := (finrank_span_finset_le_card (R := F)
      ((lead (Us U i)).image fun b => (Pi.single b (1:F) : W → F))).trans (card_image_le.trans ih)
    rw [add_mul (i+1), one_mul, add_comm]
    exact Nat.add_le_add_right this _
theorem indep (U : Submodule F (W → F)) (P : Finset W) (n : ℕ) : ∀ (i : ℕ) (X : Finset W) (v : W → F),
    X.card ≤ n → Disjoint P (lead (Us U (i+n))) → v ∈ Us U i → (∀ w, w ∉ P → w ∉ X → v w = 0) →
    ∀ w ∈ P, v w = 0 := by
  have mono : Monotone (Us U) := monotone_nat_of_le_succ (Us_le U)
  induction n with
  | zero =>
    intro i X v hX hP hv hs w hw
    by_contra ne
    obtain ⟨b, hb, h⟩ := lead_meets hv (fun c => ne (by simp [c]))
    exact h (hs b (fun c => disjoint_left.1 hP c hb) (by simp [card_eq_zero.1 (Nat.le_zero.1 hX)]))
  | succ n ih =>
    intro i X v hX hP hv hs w hw
    by_contra ne
    obtain ⟨b, hb, h⟩ := lead_meets hv (fun c => ne (by simp [c]))
    have bP : b ∉ P := fun c => disjoint_left.1 hP c (lead_mono (mono (by omega)) hb)
    have bX : b ∈ X := by by_contra c; exact h (hs b bP c)
    have := ih (i+1) (X.erase b) (v - v b • Pi.single b 1) (by rw [card_erase_of_mem bX]; omega)
      (by rw [add_right_comm]; exact hP) (sub_mem (Us_le U i hv) (Submodule.smul_mem _ _ (single_mem hb)))
      (fun x h1 h2 => by
        by_cases c : x = b
        · simp [c]
        · simp [c, hs x h1 (fun d => h2 (mem_erase.2 ⟨c, d⟩))]) w hw
    have wb : w ≠ b := fun c => bP (c ▸ hw)
    exact ne (by simpa [wb] using this)

/-- **Information sets B_w.** -/
theorem information_set {Φ : Type*} [AddCommGroup Φ] [Module F Φ] [Module.Finite F Φ] (e : W → Φ)
    (he : LinearIndependent F e) (U : Submodule F Φ) (n : ℕ) :
    ∃ B : Finset W, B.card ≤ (n+1) * finrank F U ∧ ∀ P X : Finset W, Disjoint P B → X.card ≤ n →
      ∀ v : W → F, (∀ w, w ∉ P → w ∉ X → v w = 0) → ∑ w, v w • e w ∈ U → ∀ w ∈ P, v w = 0 := by
  let L := Fintype.linearCombination F e
  have inj : Function.Injective L := he.fintypeLinearCombination_injective
  refine ⟨lead (Us (U.comap L) n), (B_card _ _).trans (Nat.mul_le_mul_left _ ?_), fun P X hP hX v hs hv =>
    indep (U.comap L) P n 0 X v hX (by rw [zero_add]; exact hP) hv hs⟩
  exact LinearMap.finrank_le_finrank_of_injective (f := L.submoduleComap U)
    fun a b h => Subtype.ext (inj (congrArg Subtype.val h))
end LowDegreeOracle.RankRule
#print axioms LowDegreeOracle.RankRule.lead_card
#print axioms LowDegreeOracle.RankRule.information_set
