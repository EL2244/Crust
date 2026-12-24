import Refine.Frazil.Counters.Tables
/-! # The factors of a product and the groups of a table

The low eight bits of a number name its factors, and the indexes of the claims have at most seven bits. The groups of fair bits are counted
by the number of bits. -/
namespace Refine.Frazil.Tables
open Rust frazil
open frazil.tables (Value Table)

/-- **Factors.** A number under 2^8 has the same factors in each longer search. -/
theorem factors_same {a : ℕ} (h : a < 2 ^ 8) (k : ℕ) : (List.range (8 + k)).filter a.testBit = factors a := by
  rw [factors, List.range_add, List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right 8 j)))]

/-- **All groups.** Each count of groups from the number of bits on gives the same script. -/
theorem keeps_same {m : Type → Type} [Monad m] {B : Type} [Inhabited B] (o : Ops m B) (T : Table) (w k : ℕ) (all fair : List B) :
    keeps o T w all fair =
      (·.1) <$> (sizes (T.bits.val + k) T.bits.val (Nat.clog 2 w + 1)).foldlM (init := (Value.Fixed false, T.bits.val)) fun x size =>
        (·, x.2 - size) <$> group o T (T.bits.val - 1 - (x.2 - size)) all ((fair.take x.2).drop (x.2 - size)) x.1 := by
  rw [keeps, sizes_same (T.bits.val + k) T.bits.val _ _ (Nat.succ_pos _) (Nat.le_add_right _ _) le_rfl]
end Refine.Frazil.Tables
