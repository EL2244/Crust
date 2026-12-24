import Rime.Turns.Proof.Covers
/-! # Rime in turns: one line of Table 1 -/
namespace Rime.Turns.Covers
open Finset
def sixSets : List (Finset (Fin 10)) := [{0, 1, 2}, {0, 1, 7}, {0, 1, 9}, {0, 2, 6}, {0, 2, 9}, {0, 5, 6}, {0, 5, 7}, {0, 5, 9}, {0, 6, 7}, {1, 2, 8}, {1,
  2, 9}, {1, 3, 7}, {1, 3, 8}, {1, 3, 9}, {1, 7, 8}, {2, 4, 6}, {2, 4, 8}, {2, 4, 9}, {2, 6, 8}, {3, 4, 5}, {3, 4,
  8}, {3, 4, 9}, {3, 5, 7}, {3, 5, 9}, {3, 7, 8}, {4, 5, 6}, {4, 5, 9}, {4, 6, 8}, {5, 6, 7}, {6, 7, 8}]
theorem six_cover : Cover 2 six := by decide +kernel
theorem six_count : #(workers 2 six (3 / 2)) = 30 := by decide +kernel
theorem six_mem : ∀ W ∈ sixSets, W ∈ workers 2 six (3 / 2) := fun W h =>
  have := (by decide +kernel : ∀ W ∈ sixSets, #W = 3 ∧ (∀ U ∈ six, ¬ W ⊆ U) ∧ ∀ i ∈ W, length six W i ≤ 3 / 2) W h
  mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, this.1⟩, this.2⟩
theorem six_eq : sixSets.toFinset = workers 2 six (3 / 2) :=
  eq_of_subset_of_card_le (fun W h => six_mem W (List.mem_toFinset.1 h)) (by rw [six_count]; decide +kernel)
theorem six_common : common 2 six (3 / 2) = 2 :=
  common_eq (fun W w => (by decide +kernel : ∀ W ∈ sixSets, ∀ U ∈ six, #(W \ U) ∣ 2) W (List.mem_toFinset.1 (six_eq.ge w)))
    ((by decide +kernel : ∃ W ∈ sixSets, ∃ U ∈ six, #(W \ U) = 2).imp fun W w => ⟨six_mem W w.1, w.2⟩)
theorem six_serves : ∀ S ∈ powersetCard 7 (univ : Finset (Fin 10)), ∃ W ∈ sixSets, W ⊆ S := fun S h => by
  obtain ⟨W, w, s⟩ := (by decide +kernel : ∀ l ∈ (List.finRange 10).sublistsLen 7, ∃ W ∈ sixSets, ∀ x ∈ W, x ∈ l)
    ((List.finRange 10).filter (· ∈ S)) (List.mem_sublistsLen.2 ⟨List.filter_sublist, by
      rw [← (mem_powersetCard.1 h).2, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]; congr 1; ext; simp⟩)
  exact ⟨W, w, fun x hx => by simpa using s x hx⟩
theorem line_six : Line 2 six 30 2 (3 / 2) 7 := ⟨six_cover, six_count, six_common,
  (by decide +kernel : ∃ W ∈ sixSets, ∃ i ∈ W, length six W i = 3 / 2).imp fun W w => ⟨six_mem W w.1, w.2⟩, fun S h => (six_serves S h).imp fun W w => ⟨six_mem W w.1, w.2⟩⟩
end Rime.Turns.Covers
