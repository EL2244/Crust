import LowerBounds.Votes.Proof.OneHop
import LowerBounds.Votes.Witness.Lists
/-! # A plain list in which every peer votes meets the premises on silent peers -/
noncomputable section
namespace LowerBounds.Votes.OneHop
open Classical Finset MeasureTheory
open scoped ENNReal

/-- The plain list at 25 validators, with a vote from every peer. -/
def toyAll : View 25 Unit Unit Unit :=
  { toy true with sent := fun _ _ => [(1, ())] }

/-- **Witness.** -/
theorem each_witness : toyAll.ReadsSignatures ∧ toyAll.Safe 17 0 ∧ toyAll.Live 8 0 := by
  refine ⟨fun ω inbox i _ _ h ha => ?_, fun K _ hK => ?_, fun F hF hc => ?_⟩
  · have : inbox i = [] := by simpa [toyAll, toy] using h
    rwa [← this, Function.update_eq_self]
  · refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun ω _ h => ?_))
    have : ((univ \ {0, 1} : Finset (Fin 25)).filter fun i => toyAll.onlyFrom K ω i ≠ []) ⊆ K := fun i hi => by
      by_contra hk
      exact (mem_filter.1 hi).2 (if_pos ⟨(mem_filter.1 hi).1, hk⟩)
    have h2 := card_le_card this
    have h3 : 15 ≤ _ := h
    omega
  · refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun ω _ h => h ?_))
    have hp : toyAll.peers.card = 23 := card_peers toyAll
    have : toyAll.peers \ F ⊆ ((univ \ {0, 1} : Finset (Fin 25)).filter fun i => toyAll.onlyFrom (toyAll.peers \ F) ω i ≠ []) :=
      fun i hi => mem_filter.2 ⟨(mem_sdiff.1 hi).1, by
        have : ¬ (i ∈ toyAll.peers ∧ i ∉ toyAll.peers \ F) := fun h' => h'.2 hi
        simp only [View.onlyFrom, if_neg this]; simp [toyAll]⟩
    have h2 := card_le_card this
    rw [card_sdiff_of_subset hF, hp, hc] at h2
    exact h2

end LowerBounds.Votes.OneHop
