import Refine.SeedEngine.Statement.Dots
import Refine.SeedEngine.Proof.Check.Math
/-! # The products of a dot join -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
variable {R : Type} [CommRing R]

theorem split_div {n o b : ℕ} (h : o < n) : (b * n + o) / n = b ∧ (b * n + o) % n = o :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero],
    by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem block_lt {a n o b : ℕ} (hb : b < a) (h : o < n) : b * n + o < a * n :=
  lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right n hb)
theorem dotLanes_at (d : Dot) (x y : List R) {r c o : ℕ} (hr : r < d.rows.val) (hc : c < d.cols.val) (ho : o < d.outer.val) :
    (dotLanes d x y).getD ((r * d.cols.val + c) * d.outer.val + o) 0 = dotLane d x y r c o := by
  rw [dotLanes, getD_range_map, if_pos (block_lt (block_lt hr hc) ho), (split_div ho).1, (split_div ho).2, (split_div hc).1, (split_div hc).2]
theorem joined_dot (z : R) (e : Dot) (w x y : List R) : dot (joinedLeft e w x) (joinedRight z e y) =
    ∑ r ∈ range e.rows.val, ∑ o ∈ range e.outer.val, w.getD (r * e.outer.val + o) 0 * ∑ c ∈ range e.cols.val, z ^ c * dotLane e x y r c o := by
  rw [dot_getD _ _ (n := e.inner.val * e.outer.val) (by simp [joinedLeft]), SeedEngine.Proof.Check.sum_blocks]
  rw [sum_congr rfl fun b hb => sum_congr rfl fun o ho => by
    rw [joinedLeft, joinedRight, getD_range_map, getD_range_map, if_pos (block_lt (mem_range.1 hb) (mem_range.1 ho)),
      if_pos (block_lt (mem_range.1 hb) (mem_range.1 ho)), (split_div (mem_range.1 ho)).1, (split_div (mem_range.1 ho)).2]]
  simp only [sum_mul_sum]
  simp only [dotLane, mul_sum]
  rw [sum_comm, sum_comm (s := range e.rows.val)]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring
theorem joins : Joins := by
  intro R _ z d g w x
  dsimp only
  rw [joined_dot, overLanes]
  by_cases h : Swaps d g
  · simp only [asRead, laneOf, if_pos h, swapped]
    refine sum_congr rfl fun r hr => sum_congr rfl fun o ho => congrArg _ (sum_congr rfl fun c hc => congrArg _ ?_)
    rw [dotLanes_at d _ _ (mem_range.1 hc) (mem_range.1 hr) (mem_range.1 ho)]
    exact sum_congr rfl fun b _ => mul_comm _ _
  · simp only [asRead, laneOf, if_neg h]
    refine sum_congr rfl fun r hr => sum_congr rfl fun o ho => congrArg _ (sum_congr rfl fun c hc => congrArg _ ?_)
    rw [dotLanes_at d _ _ (mem_range.1 hr) (mem_range.1 hc) (mem_range.1 ho)]

end Refine.SeedEngine.Batch.Check.Proof.Dots
