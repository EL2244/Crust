import Packed.Statement
/-! # A run can show as many columns as the bound allows -/
namespace Packed.Witness
open Finset
/-- With at least P' + 128 columns, some run shows exactly P' + 128 of them. -/
def ShownTight : Prop := ∀ M P' : ℕ, P' + 128 ≤ M → ∃ s : Shown M P', s.cols.card = P' + 128
theorem shownTight : ShownTight := fun M P' h => by
  obtain ⟨J, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M))) (n := P' + 128) (by simpa using h)
  obtain ⟨A, a, e⟩ := exists_subset_card_eq (s := J) (n := P') (by omega)
  refine ⟨⟨A, J \ A, e.le, by rw [card_sdiff_of_subset a]; omega⟩, ?_⟩
  rw [Shown.cols, union_sdiff_of_subset a, c]
end Packed.Witness
