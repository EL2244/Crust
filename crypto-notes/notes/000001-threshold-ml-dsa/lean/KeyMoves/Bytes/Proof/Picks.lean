import KeyMoves.Bytes.Statement.Claim

/-! # The sets that the proof picks exist for all public keys -/
namespace KeyMoves.Bytes
open Finset

theorem picksOnBytes : PicksOnBytes := by
  intro T F P
  have plus (K : Com (On T)) : ∃ X, Admissible P F K → bad P F K ⊆ X ∧ X ⊆ K.all ∧ #X = K.f := by
    by_cases h : Admissible P F K
    · obtain ⟨X, hX⟩ := exists_subsuperset_card_eq (s := bad P F K) (t := K.all) (filter_subset _ _) h.2
        (by have := h.1.2.2.1; simp only [Com.all, Nat.card_Icc]; omega)
      exact ⟨X, fun _ => hX⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  have own (K : Com (On T)) (L : Finset ℕ) : ∃ U, Admissible P F K → (F.design.forest K .own L).Fits F.design L K .own →
      U ∈ (F.design.forest K .own L).family ∧ bad P F K ∩ L ⊆ U := by
    by_cases h : Admissible P F K ∧ (F.design.forest K .own L).Fits F.design L K .own
    · obtain ⟨h1, -, h2, h3⟩ := h.2.2.2.1 rfl
      obtain ⟨X, hX, hL, hc⟩ := exists_subsuperset_card_eq (s := bad P F K ∩ L) (t := L) inter_subset_right
        ((card_le_card inter_subset_left).trans h.1.2) (by omega)
      obtain ⟨U, hU, hXU⟩ := h2 X (mem_powersetCard.2 ⟨hL, hc⟩)
      exact ⟨U, fun _ _ => ⟨hU, hX.trans hXU⟩⟩
    · exact ⟨∅, fun a b => absurd ⟨a, b⟩ h⟩
  choose p hp using plus
  choose o ho using own
  exact ⟨⟨p, o⟩, hp, ho⟩

end KeyMoves.Bytes
