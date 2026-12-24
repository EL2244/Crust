import Sylvanite.Spec.Lemmas.Math.Merkle
import Sylvanite.Spec.Merkle
/-!
Lemmas for Merkle trees: the leaves fix every node, and the positions opened at a level are siblings of current
positions.
-/
namespace Sylvanite.Merkle
variable {D : Type}

/-- The leaves fix every node. -/
theorem IsTree.unique {node : ℕ → D → D → D} {logN : ℕ} {leaf t t' : ℕ → D}
    (h : IsTree node logN leaf t) (h' : IsTree node logN leaf t') :
    ∀ i, 1 ≤ i → i < 2 * 2 ^ logN → t i = t' i := by
  intro i
  induction hk : 2 * 2 ^ logN - i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    intro h1 h2
    by_cases hi : i < 2 ^ logN
    · rw [h.inner i h1 hi, h'.inner i h1 hi, ih _ (by omega) (2 * i) rfl (by omega) (by omega),
        ih _ (by omega) (2 * i + 1) rfl (by omega) (by omega)]
    · obtain ⟨x, rfl⟩ : ∃ x, i = 2 ^ logN + x := ⟨i - 2 ^ logN, by omega⟩
      rw [h.leaf x (by omega), h'.leaf x (by omega)]

theorem mem_openLevel_fst {cur : List ℕ} {k : ℕ} (h : k ∈ (openLevel cur).1) :
    ∃ i ∈ cur, k = sibling i := by
  fun_induction openLevel cur with
  | case1 => simp at h
  | case2 i => simpa using h
  | case3 i j r hc ih => obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, by simp [h1], h2⟩
  | case4 i j r hc ih =>
    rcases List.mem_cons.1 h with h | h
    · exact ⟨i, by simp, h⟩
    · obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, List.mem_cons_of_mem _ h1, h2⟩

end Sylvanite.Merkle
