import Aggregate.Outer.Statement.Entries

open Finset Aggregate.Iop.Decode
open scoped Classical

namespace Aggregate.Iop.Entries

theorem enum_list {α : Type} (l : List α) {k : ℕ} (h : l.length ≤ k) (d : α) :
    (∀ x ∈ l, ∃ c < k, l.getD c d = x) ∧ ∀ c, l.getD c d ∈ l ∨ l.getD c d = d := by
  constructor
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
    exact ⟨c, by omega, by simp [List.getD_eq_getElem?_getD, hc]⟩
  · intro c
    by_cases hc : c < l.length
    · left; simp [List.getD_eq_getElem?_getD, hc]
    · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hc)]

theorem listed_subset {n : ℕ} {pairLists : List (List (ℕ × Bytes))} (hO : (Call.each pairLists).Ok n)
    {r : ℕ} (hr : r < pairLists.length) :
    listed (pairLists.getD r []) ⊆ range n ∧ (listed (pairLists.getD r [])).Nonempty := by
  have hm : pairLists.getD r [] ∈ pairLists := by simp [List.getD_eq_getElem?_getD, hr]
  obtain ⟨h1, -, h3⟩ := hO.2.2 _ hm
  constructor
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    exact mem_range.2 (h3 p hp)
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h1
    exact ⟨p.1, List.mem_toFinset.2 (List.mem_map_of_mem hp)⟩

end Aggregate.Iop.Entries
