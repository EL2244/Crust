import Aggregate.Outer.Statement.Entries

open Finset Aggregate.Iop.Decode

namespace Aggregate.Iop.Entries

namespace Shape
variable {s : Shape} {n t o i : ℕ}

theorem shard_index (ho : o < s.H) : s.shard (s.index t o) = t := by
  unfold shard index
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho, add_zero]

theorem offset_index (ho : o < s.H) : s.offset (s.index t o) = o := by
  unfold offset index
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ho]

theorem lt_indices : o < s.indices n t ↔ o < s.H ∧ s.index t o < n := by
  unfold indices index; omega

end Shape

theorem index_class : ClassStmt := by
  refine ⟨fun n hn => ?_, by decide, by decide, by decide, by decide, ?_⟩
  · unfold classOf
    split_ifs <;> simp [Shape.Holds, Shape.H, Shape.shards] <;> omega
  · simp [Shape.Holds, Shape.H, Shape.shards]

end Aggregate.Iop.Entries
