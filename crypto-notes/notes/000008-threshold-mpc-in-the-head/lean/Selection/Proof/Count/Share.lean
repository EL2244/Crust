import Selection.Proof.Count.Main
/-! Distinct objects that name counted sets. -/
namespace Selection.Count

theorem length_le_count {α : Type} {τ Q : Nat} {l : List Shape} {xs : List α} (hx : xs.Nodup) (leaves : α → List Nat)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, leaves x = leaves y → x = y) (mem : ∀ x ∈ xs, ∃ s ∈ l, Counted τ Q s ∧ s.1 = leaves x) :
    xs.length ≤ count τ Q l := by
  rw [count, List.countP_eq_length_filter, ← List.length_map leaves, ← List.length_map Prod.fst]
  refine List.Nodup.length_le_of_subset (List.pairwise_map.2 (hx.imp_of_mem fun hx hy ne e => ne (inj _ hx _ hy e))) ?_
  intro _ h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨s, h1, h2, h3⟩ := mem x hx
  exact List.mem_map.2 ⟨s, List.mem_filter.2 ⟨h1, by simpa using h2⟩, h3⟩

end Selection.Count
