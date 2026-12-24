import KeyMoves.Statement.Claims

/-! # The sets that the proof picks exist -/
namespace KeyMoves
open Finset

theorem picksExist : PicksExist := by
  intro T D
  have plus (K : Com T) : ∃ X, K.Admissible D → K.bad D ⊆ X ∧ X ⊆ K.all ∧ #X = K.f := by
    by_cases h : K.Admissible D
    · obtain ⟨X, hX⟩ := exists_subsuperset_card_eq (s := K.bad D) (t := K.all) (filter_subset _ _) h.2
        (by have := h.1.2.2.1; simp only [Com.all, Nat.card_Icc]; omega)
      exact ⟨X, fun _ => hX⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  have own (K : Com T) (L : Finset ℕ) : ∃ U, K.Admissible D → (D.forest K .own L).Fits D L K .own →
      U ∈ (D.forest K .own L).family ∧ K.bad D ∩ L ⊆ U := by
    by_cases h : K.Admissible D ∧ (D.forest K .own L).Fits D L K .own
    · obtain ⟨h1, -, h2, h3⟩ := h.2.2.2.1 rfl
      obtain ⟨X, hX, hL, hc⟩ := exists_subsuperset_card_eq (s := K.bad D ∩ L) (t := L) inter_subset_right
        ((card_le_card inter_subset_left).trans h.1.2) (by omega)
      obtain ⟨U, hU, hXU⟩ := h2 X (mem_powersetCard.2 ⟨hL, hc⟩)
      exact ⟨U, fun _ _ => ⟨hU, hX.trans hXU⟩⟩
    · exact ⟨∅, fun a b => absurd ⟨a, b⟩ h⟩
  choose p hp using plus
  choose o ho using own
  exact ⟨⟨p, o⟩, hp, ho⟩

end KeyMoves
