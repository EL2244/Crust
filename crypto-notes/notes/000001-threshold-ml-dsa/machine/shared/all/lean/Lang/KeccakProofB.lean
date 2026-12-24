import Lang.KeccakMath
import Lang.ArraysMore
/-! Facts on arrays and on the sponge that the loops of the procedures use. -/
namespace Threshold.Lang.Kp
open Threshold.Keccak hiding rotl

theorem wr25 {e : Vec} (h : e.size = 25) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : Nat) :
    wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr e 0 v0) 1 v1) 2 v2) 3 v3) 4 v4) 5 v5) 6 v6) 7 v7) 8 v8) 9 v9) 10 v10) 11 v11) 12 v12) 13 v13) 14 v14) 15 v15) 16 v16) 17 v17) 18 v18) 19 v19) 20 v20) 21 v21) 22 v22) 23 v23) 24 v24 = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24].toArray := by
  refine vec_ext (by simp [h]) fun i hi => ?_
  simp only [size_wr, h] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  refine Eq.trans ?_ (rd_toArray _).symm
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rd_wr, size_wr, h, Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, if_true, if_false] <;> rfl

theorem wr8 {e : Vec} (h : e.size = 8) (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    wr (wr (wr (wr (wr (wr (wr (wr e 0 v0) 1 v1) 2 v2) 3 v3) 4 v4) 5 v5) 6 v6) 7 v7 = [v0, v1, v2, v3, v4, v5, v6, v7].toArray := by
  refine vec_ext (by simp [h]) fun i hi => ?_
  simp only [size_wr, h] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  refine Eq.trans ?_ (rd_toArray _).symm
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rd_wr, size_wr, h, Nat.reduceEqDiff, Nat.reduceLT, and_self, false_and, if_true, if_false] <;> rfl

theorem feed_take_succ (r : Nat) (s : State × Nat) (m : Vec) {k : Nat} (h : k < m.size) :
    feed r s (m.toList.take (k + 1)) = step r (feed r s (m.toList.take k)) (rd m k) := by
  have hk : k < m.toList.length := by simpa using h
  rw [List.take_succ_eq_append_getElem hk, feed_append]
  have : m.toList[k] = rd m k := by simp [rd, Array.getD, h]
  rw [this]; rfl

theorem step_full {r p : Nat} (A : State) (b : Nat) (h : p + 1 = r) : step r (A, p) b = (f (xorByte A p b), 0) := if_pos h
theorem step_part {r p : Nat} (A : State) (b : Nat) (h : p + 1 ≠ r) : step r (A, p) b = (xorByte A p b, p + 1) := if_neg h

/-- Byte i of the output from the padded state C. -/
def outByte (r : Nat) (C : State) (i : Nat) : Nat := byte (Nat.repeat f (i / r + 1) C) (i % r)
theorem outByte_block {r j : Nat} (C : State) (i : Nat) (h : j < r) : outByte r C (r * i + j) = byte (Nat.repeat f (i + 1) C) j := by
  unfold outByte
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem block_le {r i n : Nat} (h : i < n / r) : r * i + r ≤ n :=
  calc r * i + r = r * (i + 1) := rfl
    _ ≤ r * (n / r) := Nat.mul_le_mul_left _ h
    _ ≤ n := Nat.mul_div_le ..

end Threshold.Lang.Kp
