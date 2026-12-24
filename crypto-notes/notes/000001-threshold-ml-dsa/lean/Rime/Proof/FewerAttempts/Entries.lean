import Rime.Proof.Bound.Statement.Num
namespace Rime.Num
theorem entries_of {P : Row × EntryMasked → Prop}
    (h : ∀ x ∈ rows.zip tableMasked, ∀ K, x.1.t < K → K ≤ x.1.K → P ({ x.1 with K := K }, x.2)) : ∀ x ∈ entriesMasked, P x := fun _ m => by
  obtain ⟨x, hx, m₁⟩ := List.mem_flatMap.1 m
  obtain ⟨ρ, m₂, rfl⟩ := List.mem_map.1 m₁
  obtain ⟨K, a, b, rfl⟩ := Row.mem_fewer.1 m₂
  exact h x hx K a b
theorem entry_allowed : ∀ x ∈ entriesMasked, x.1 ∈ allowed := entries_of fun x hx K a b =>
  mem_allowed.2 ⟨x.1, (List.of_mem_zip hx).1, K, a, b, rfl⟩
theorem entry_of : ∀ ρ ∈ allowed, ∃ x, (ρ, x) ∈ entriesMasked := lowered fun ρ hρ K a b => by
  have e : rows.length = tableMasked.length := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
  have hz : i < (rows.zip tableMasked).length := by rw [List.length_zip, ← e, min_self]; exact hi
  have m := List.getElem_mem hz
  rw [List.getElem_zip] at m
  exact ⟨_, List.mem_flatMap.2 ⟨_, m, List.mem_map.2 ⟨_, Row.mem_fewer.2 ⟨K, a, b, rfl⟩, rfl⟩⟩⟩
end Rime.Num
