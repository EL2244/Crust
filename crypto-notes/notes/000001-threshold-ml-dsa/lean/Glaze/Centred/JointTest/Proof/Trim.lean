import Glaze.Centred.JointTest.Statement.Steer
import Glaze.Finer.JointTest.Statement.Nonce
/-! # Cells of both widths -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Finset
variable (ten : Bool) (x y : Pad 11) (w : Common.Vec 6 Fq)

theorem trim_val (i) : (trim ten x i).val = if ten then 2 * ((x i).val / 2) else (x i).val := by
  have : (x i).val < 2048 := ZMod.val_lt _
  cases ten
  · rfl
  · exact ZMod.val_cast_of_lt (by omega)
theorem trim_add_trim : trim ten (x + trim ten y) = trim ten x + trim ten y := funext fun i => ZMod.val_injective _ <| by
  have : (x i).val < 2048 := ZMod.val_lt _
  have : (y i).val < 2048 := ZMod.val_lt _
  rw [trim_val, Pi.add_apply, Pi.add_apply, ZMod.val_add, ZMod.val_add, trim_val, trim_val]
  cases ten <;> simp only [Bool.false_eq_true, if_true, if_false]
  omega
theorem trim_zero : trim ten 0 = 0 := funext fun i => ZMod.val_injective _ (by rw [trim_val]; simp)
theorem trim_trim : trim ten (trim ten x) = trim ten x := by simpa only [zero_add, trim_zero] using trim_add_trim ten 0 x
theorem trim_trim_add : trim ten (trim ten x + y) = trim ten x + trim ten y := by rw [add_comm, trim_add_trim, add_comm]
theorem trim_sub_trim : trim ten (x - trim ten y) = trim ten x - trim ten y :=
  eq_sub_of_add_eq (by rw [← trim_add_trim, sub_add_cancel])
theorem cellsAt_eq : cellsAt ten w = trim ten (cells w) := funext fun i => by
  have : (w i).val < 8380417 := ZMod.val_lt _
  cases ten
  · rfl
  · refine (ZMod.natCast_eq_natCast_iff' ..).2 ?_
    rw [cells, ZMod.val_natCast]
    omega
theorem trim_cellsAt : trim ten (cellsAt ten w) = cellsAt ten w := by rw [cellsAt_eq, trim_trim]
theorem trim_cellsAt_add : trim ten (cellsAt ten w + x) = cellsAt ten w + trim ten x := by rw [cellsAt_eq, trim_trim_add]
theorem trim_sub_cellsAt : trim ten (x - cellsAt ten w) = trim ten x - cellsAt ten w := by rw [cellsAt_eq, trim_sub_trim]
theorem trim_sum {ι : Type} (s : Finset ι) (f : ι → Pad 11) : trim ten (∑ l ∈ s, trim ten (f l)) = ∑ l ∈ s, trim ten (f l) := by
  induction s using Finset.cons_induction with
  | empty => exact trim_zero ten
  | cons a s h ih => rw [sum_cons, trim_trim_add, ih]
theorem trim_sub_sum {ι : Type} (s : Finset ι) (f : ι → Pad 11) :
    trim ten (x - ∑ l ∈ s, trim ten (f l)) = trim ten x - ∑ l ∈ s, trim ten (f l) := by
  rw [← trim_sum, trim_sub_trim]

variable (R : Rules) (k : Public) {x y}
/-- Steering reads the opened sum in the width of its cells. -/
theorem high_congr (h : trim R.ten x = trim R.ten y) : R.high k x = R.high k y := by
  have p : R.point k x = R.point k y := by unfold Rules.point Rules.offset summed; rw [h]
  funext j i
  unfold Rules.high Rules.move
  rw [p, h]
/-- The first cell, in the width of the rules. -/
def firstCell (ten : Bool) (x : Pad 11) : ℕ := if ten then (x 0).val / 2 else (x 0).val
theorem firstCell_trim (x : Pad 11) : firstCell ten (trim ten x) = firstCell ten x := by
  unfold firstCell
  rw [trim_val]
  cases ten <;> simp
theorem pick_congr (h : trim R.ten x = trim R.ten y) : R.pick k x = R.pick k y := by
  have p : firstCell R.ten x = firstCell R.ten y := by rw [← firstCell_trim, h, firstCell_trim]
  funext c
  unfold firstCell at p
  unfold Rules.pick
  rw [p, h]
end JointTest.Proof
