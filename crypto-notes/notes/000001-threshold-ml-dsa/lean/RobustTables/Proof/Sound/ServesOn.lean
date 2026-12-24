import RobustTables.Statement.Progress

/-! # Stock serves on -/
noncomputable section
namespace RobustTables
open Common MoulinTables Finset Function Classical Firm

theorem servesOn : ServesOn := fun p X C ε Q B x κ n msg ok hC blame makers hx hκ hn => by
  obtain ⟨hN, hT, -⟩ := ok.holders
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq (s := univ \ C) (n := p.T) (by
    rw [card_univ_diff, Fintype.card_fin]; omega)
  refine ⟨S, fun j hj => mem_sdiff.2 ⟨mem_univ _, fun h => (mem_sdiff.1 (sub hj)).2 (blame h)⟩, card, fun y hy => sub.trans (makers y ?_),
    by simp [Listing.items], by simp, by simp, hn, ?_, by simp, by simp⟩
  · simp only [Listing.items, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    tauto
  · intro y hy
    rw [List.mem_singleton.1 hy]
    exact ⟨hκ, x, hx, rfl, rfl⟩

end RobustTables
