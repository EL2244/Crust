import Refine.RimeEarned.Statement.Groups
/-! # The members of a set

A set's members are read from its low 32 bits. A row has at most 32 parties. -/
namespace Refine.RimeEarned.Counters

/-- **Members.** On each row, a set of parties has the same members in each longer search. -/
theorem members_same : ∀ ρ ∈ rows, ∀ Z < 2 ^ ρ.N, ∀ k, (List.range (32 + k)).filter Z.testBit = Groups.members Z := by
  intro ρ hρ Z hZ k
  have h : Z < 2 ^ 32 := hZ.trans_le (Nat.pow_le_pow_right (by norm_num) ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 32) ρ hρ))
  rw [Groups.members, List.range_add, List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right 32 j)))]
end Refine.RimeEarned.Counters
