import LargeTables.Proof.Join.Values.Defs

/-! # For a key that passes, the comparisons on R and on D agree -/
namespace LargeTables.Run.Blank
open MoulinCores.Circuits (Bit)

theorem compare_same {R Y y D : ℕ} (hR : R < 2 ^ 64) (hY : Y ≤ y) (hy : y < 2 ^ 63) (h0 : 0 < y) (hD : D = (R + Y) % 2 ^ 64) :
    ((if R < (D + 1) % 2 ^ 64 then 1 else 0) + if R < (D + 2 ^ 64 - y) % 2 ^ 64 then 1 else 0 : Bit) =
      (if D < (D + 1) % 2 ^ 64 then 1 else 0) + if D < (D + 2 ^ 64 - y) % 2 ^ 64 then 1 else 0 := by
  norm_num at hR hy hD ⊢
  split_ifs <;> first | rfl | (exfalso; omega)

end LargeTables.Run.Blank
