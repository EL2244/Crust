import Refine.Flat203.Proof.Opening
/-! # The steps of parents and pairedOf at a place in a list -/
namespace Refine.Flat203
open Aggregate.Iop Aggregate.Flat3

/-- The index at place i has its sibling at the next place. -/
def Both (l : List ℕ) (i : ℕ) : Prop := l.getD i 0 % 2 = 0 ∧ i + 1 < l.length ∧ l.getD (i + 1) 0 = l.getD i 0 + 1

theorem drop_two {α : Type} (l : List α) {i : ℕ} (h : i + 1 < l.length) : l.drop i = l[i] :: l[i + 1] :: l.drop (i + 2) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
theorem parents_both {l : List ℕ} {i : ℕ} (h : Both l i) :
    parents (l.drop i) = (l.getD i 0 / 2 :: (parents (l.drop (i + 2))).1, (parents (l.drop (i + 2))).2) := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [List.getD_eq_getElem _ _ (by omega : i < l.length)] at h0 h2 ⊢
  rw [List.getD_eq_getElem _ _ h1] at h2
  rw [drop_two l h1, parents, if_pos ⟨h0, h2⟩]
theorem parents_one {l : List ℕ} {i : ℕ} (hi : i < l.length) (h : ¬ Both l i) :
    parents (l.drop i) = (l.getD i 0 / 2 :: (parents (l.drop (i + 1))).1, (parents (l.drop (i + 1))).2 + 1) := by
  rw [List.getD_eq_getElem _ _ hi]
  by_cases c : i + 1 < l.length
  · rw [drop_two l c, parents, if_neg fun x => h ⟨by rw [List.getD_eq_getElem _ _ hi]; exact x.1, c,
      by rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ c]; exact x.2⟩, List.drop_eq_getElem_cons c]
  · rw [List.drop_eq_getElem_cons hi, List.drop_of_length_le (by omega : l.length ≤ i + 1)]
    simp [parents]

variable [F : Frame]
theorem paired_both {l : List (ℕ × Dig)} {i : ℕ} (h : Both (l.map Prod.fst) i) (h1 : i + 1 < l.length) (w : List Word) :
    pairedOf (l.drop i) w = (pairedOf (l.drop (i + 2)) w).map fun x => ((l[i].1 / 2, l[i].2, l[i + 1].2) :: x.1, x.2) := by
  obtain ⟨h0, -, h2⟩ := h
  rw [List.getD_eq_getElem _ _ (by simp; omega : i < (l.map Prod.fst).length), List.getElem_map] at h0 h2
  rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map] at h2
  rw [drop_two l h1, pairedOf, if_pos ⟨h0, h2⟩]
theorem paired_one {l : List (ℕ × Dig)} {i : ℕ} (hi : i < l.length) (h : ¬ Both (l.map Prod.fst) i) (w : List Word) :
    pairedOf (l.drop i) w = (besideOf l[i] w).bind fun x => (pairedOf (l.drop (i + 1)) x.2).map fun y => (x.1 :: y.1, y.2) := by
  by_cases c : i + 1 < l.length
  · rw [drop_two l c, pairedOf, if_neg fun x => h ⟨by simpa [hi] using x.1, by simpa using c, by simpa [hi, c] using x.2⟩,
      List.drop_eq_getElem_cons c]
  · rw [List.drop_eq_getElem_cons hi, List.drop_of_length_le (by omega : l.length ≤ i + 1), pairedOf]
    cases besideOf l[i] w <;> simp [pairedOf]

end Refine.Flat203
