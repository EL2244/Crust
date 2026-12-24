import RobustTools.Statement.Grids
import RobustTools.Proof.FormsBase
import RobustTools.Proof.Verdict
/-! Rows with products of their own and rows of grids, as rows over one list of right factors. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
namespace Grids.Lines
variable {η K : Type} [CommRing K]

/-- A row whose left factors are zero outside the middle part reads this part alone. -/
theorem eval_mid (q : Row η K) (pre mid post : List (η → K)) (v : η) (a : ∀ k < pre.length, q.left k v = 0)
    (b : ∀ k, q.left (pre.length + mid.length + k) v = 0) :
    q.eval (pre ++ mid ++ post) v = ∑ k ∈ range mid.length, q.left (pre.length + k) v * (mid.map (· v)).getD k 0 + q.rest v := by
  simp only [Row.eval, List.length_append, sum_range_add, b, zero_mul, sum_const_zero, add_zero]
  rw [sum_eq_zero (s := range pre.length) fun k hk => by rw [a k (mem_range.1 hk), zero_mul], zero_add]
  congr 1
  refine sum_congr rfl fun k hk => congrArg _ ?_
  have := mem_range.1 hk
  simp only [List.map_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp

/-- A sum over places `i m + o`, of terms that are zero off the lane `o`. -/
theorem sum_lane (n : ℕ) {m o : ℕ} (ho : o < m) (φ : ℕ → K) :
    ∑ k ∈ range (n * m), (if k % m = o then φ k else 0) = ∑ i ∈ range n, φ (i * m + o) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    rw [sum_eq_single_of_mem o (mem_range.2 ho) fun k hk ne => if_neg (by rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hk)]),
      if_pos (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ho])]

theorem sum_list (n : ℕ) (φ : ℕ → K) : ((List.range n).map φ).sum = ∑ i ∈ range n, φ i := by
  induction n <;> simp [List.range_succ, sum_range_succ, *]
theorem div_lane {m o : ℕ} (ho : o < m) (i : ℕ) : (i * m + o) / m = i := by
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
theorem mod_lane {m o : ℕ} (ho : o < m) (i : ℕ) : (i * m + o) % m = o := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ho]
theorem lt_lane {n m i o : ℕ} (hi : i < n) (ho : o < m) : i * m + o < n * m := by nlinarith

theorem line_eval (g : Grid η K) (θ : ℕ → K) (pre post : List (η → K)) (v : η) (r : ℕ) {o : ℕ} (ho : o < g.outer) :
    (g.line θ pre.length r o).eval (pre ++ g.entries θ ++ post) v = ∑ c ∈ range g.cols, θ c * g.lane r c o v := by
  have len : (g.entries θ).length = g.inner * g.outer := by simp [Grid.entries]
  rw [eval_mid _ _ _ _ _ (fun k hk => by simp only [Grid.line]; rw [if_neg (by omega)]; rfl)
    (fun k => by simp only [Grid.line]; rw [if_neg (by omega)]; rfl), len]
  rw [sum_congr rfl (g := fun k => if k % g.outer = o then
      g.left r (k / g.outer) o v * ∑ c ∈ range g.cols, θ c * g.right c (k / g.outer) (k % g.outer) v else 0) fun k hk => by
    have := mem_range.1 hk
    simp only [Grid.line, Nat.add_sub_cancel_left, Nat.le_add_right, Nat.add_lt_add_iff_left, this, true_and]
    split_ifs
    · simp [Grid.entries, List.getD_eq_getElem?_getD, this]
    · simp, sum_lane _ ho]
  simp only [div_lane ho, mod_lane ho, Grid.line, Grid.lane, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
end Grids.Lines
open Grids Grids.Lines

theorem Grids.loneRow : LoneRow := fun η K _ q pre post v => by
  rw [eval_mid _ _ _ _ _ (fun k hk => by simp only [lone]; rw [if_neg (by omega)]; rfl)
    (fun k => by simp only [lone]; rw [if_pos (by omega), List.getD_eq_default _ _ (by simp; omega)]; rfl), Quad.eval,
    ← Proof.Form.sum_getD (q.prods.map fun y => y.1 v * y.2 v) (n := (q.prods.map (·.2)).length) (by simp)]
  refine congrArg (· + _) (sum_congr rfl fun k hk => ?_)
  have : k < q.prods.length := by simpa using hk
  simp [lone, List.getD_eq_getElem?_getD, this]

theorem Grids.gridRows : GridRows := fun η K _ g θ pre post v => by
  refine ⟨fun r o ho => line_eval g θ pre post v r ho, fun ω b hb o ho => ?_, fun V _ _ free inside => ⟨fun k r hr c hc o ho => ?_, fun k q hq => ?_⟩⟩
  · have e : ((g.lines θ pre.length).zipIdx.map fun y => ω y.2 * y.1.left (pre.length + (b * g.outer + o)) v) =
        (List.range (g.rows * g.outer)).map fun i => if i % g.outer = o then ω i * g.left (i / g.outer) b o v else 0 := by
      refine List.ext_getElem (by simp [Grid.lines]) fun i _ _ => ?_
      simp only [Grid.lines, Grid.line, List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add, Nat.add_sub_cancel_left, Nat.le_add_right,
        Nat.add_lt_add_iff_left, lt_lane hb ho, true_and, div_lane ho, mod_lane ho, eq_comm (a := o)]
      split_ifs with w
      · rw [w]
      · simp
    rw [e, sum_list, sum_lane _ ho]
    simp only [div_lane ho]
  · have z := k _ (List.mem_map_of_mem (List.mem_range.2 (lt_lane hr ho)))
    rw [div_lane ho, mod_lane ho, line_eval g θ pre post v r ho, ← Fin.sum_univ_eq_sum_range (fun c => θ c * g.lane r c o v)] at z
    choose y hy using fun c : Fin g.cols => inside r hr c c.2 o ho
    simp only [← hy] at z
    have := congrFun ((Proof.joinedRows V K _ _ free y).1 z) ⟨c, hc⟩
    rw [← hy ⟨c, hc⟩, this]
    exact map_zero _
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    have hi := List.mem_range.1 hi
    have pos : 0 < g.outer := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    rw [line_eval g θ pre post v _ (Nat.mod_lt _ pos)]
    exact sum_eq_zero fun c hc => by rw [k _ ((Nat.div_lt_iff_lt_mul pos).2 hi) c (mem_range.1 hc) _ (Nat.mod_lt _ pos), mul_zero]

end RobustTools
