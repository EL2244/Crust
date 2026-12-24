import Refine.GlazeLasting.Statement.Code
import Refine.GlazeLasting.Proof.Code.Math
/-! # Rows, extensions and sums as weighted sums -/
noncomputable section
namespace Refine.GlazeLasting.Code
open Finset Polynomial

theorem cast_ne {n : ℕ} (h0 : n ≠ 0) (h : n < 2 ^ 50) : (n : ZQ) ≠ 0 := fun e =>
  h0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n Q).1 e) (h.trans (by norm_num [Q])))
theorem far (a b : ℕ) (ha : a < 64) (hb : b < 64) (e : (a : ZQ) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b Q).1 e
  rwa [Nat.mod_eq_of_lt (ha.trans (by norm_num [Q])), Nat.mod_eq_of_lt (hb.trans (by norm_num [Q]))] at this
/-- Value j with the sign of its weight. -/
def turned (m : ℕ) (v : List ZQ) (j : ℕ) : ZQ := (sg m j : ℤ) * v.getD j 0

theorem row_eval (v : List ZQ) (c : Fin 31) : atCols (through 1 12 v) c = ∑ j ∈ range 12, (wt 12 (j + 1) (13 + c.val) : ℕ) * turned 12 v j := by
  rw [atCols, through, eval_through far 1 12 (by omega) _ _ _ (row_weights c c.2)]
  exact sum_congr rfl fun j _ => by rw [turned]; push_cast; ring
theorem extend_high (v : List ZQ) (c : Fin 31) (h : 23 ≤ c.val) :
    extend v c = ∑ j ∈ range 23, (wt 23 (j + 1) (24 + (c.val - 23)) : ℕ) * turned 23 v j := by
  have := opened_weights (c.val - 23) (by omega)
  rw [show 23 + (c.val - 23) = c.val by omega] at this
  rw [extend, atCols, through, eval_through far 13 23 (by omega) _ _ _ this]
  exact sum_congr rfl fun j _ => by rw [turned]; push_cast; ring
theorem extend_low (v : List ZQ) (c : Fin 31) (h : c.val < 23) : extend v c = v.getD c 0 := by
  rw [extend, atCols, through]
  exact Lagrange.eval_interpolate_at_node (v := fun j => ((13 + j : ℕ) : ZQ)) (fun j => v.getD j 0) (fun a ha b hb e => by
    have := far _ _ (by have := mem_range.1 (mem_coe.1 ha); omega) (by have := mem_range.1 (mem_coe.1 hb); omega) e
    omega) (mem_range.2 h)
theorem tot_eq (j : ℕ) : tot j 12 = ∑ p ∈ range 12, wt 23 (23 - j) (24 + (11 - p)) := by
  rw [tot, ← sum_range_reflect]; rfl
theorem total_eq (v : List ZQ) : total v = ∑ j ∈ range 23, (tot j 12 : ℕ) * turned 23 v j := by
  rw [total, summed, through, sum_congr rfl fun p hp => eval_through far 13 23 (by omega) _ _ _ (point_weights p (mem_range.1 hp)), sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [tot_eq, turned]; push_cast
  rw [sum_mul]; exact sum_congr rfl fun p _ => by ring
theorem total_congr {u v : List ZQ} (h : ∀ j < 23, u.getD j 0 = v.getD j 0) : total u = total v := by
  rw [total_eq, total_eq]; exact sum_congr rfl fun j hj => by rw [turned, turned, h j (mem_range.1 hj)]
theorem total_push (v : List ZQ) (h : v.length = 22) (x : ZQ) : total (v ++ [x]) = total v + (tot 22 12 : ℕ) * x := by
  rw [total_eq, total_eq, sum_range_succ _ 22, sum_range_succ _ 22]
  have a : turned 23 (v ++ [x]) 22 = x := by simp [turned, sg, List.getD_eq_getElem?_getD, h]
  have b : turned 23 v 22 = 0 := by simp [turned, List.getD_eq_getElem?_getD, h]
  rw [a, b, mul_zero, add_zero]
  refine congrArg (· + ((tot 22 12 : ℕ) : ZQ) * x) (sum_congr rfl fun j hj => ?_)
  rw [turned, turned, List.getD_append _ _ _ _ (by have := mem_range.1 hj; omega)]
theorem total_unit : total (.replicate 22 0 ++ [1]) = (tot 22 12 : ℕ) := by
  rw [total_push _ (by simp), total_eq, sum_eq_zero, zero_add, mul_one]
  intro j _
  rw [turned, show (List.replicate 22 (0 : ZQ)).getD j 0 = 0 by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl, mul_zero, mul_zero]
theorem completes : Completes := fun v t h => by
  rw [total_push _ (by simp; omega), last, total_unit, mul_div_cancel₀ _ (cast_ne tot_last (tot_small 22 (by omega) 12 le_rfl))]; ring
theorem atCols_nil : atCols (through 1 12 []) = 0 := funext fun c => by simp [row_eval, turned]
theorem encode_get (v : List ZQ) (r : ℕ) : (encode v).getD r 0 = atCols (through 1 12 (v.drop (12 * r))) := by
  rw [encode, List.getD_eq_getElem?_getD]
  by_cases h : r < (v.length + 11) / 12
  · simp [h]
  · rw [List.drop_eq_nil_of_le (by omega), atCols_nil, List.getElem?_eq_none (by simpa using h)]; rfl
theorem bang_getD (T : List Cols) (r : ℕ) : T[r]! = T.getD r 0 := by simp [List.getElem!_eq_getElem?_getD]; rfl
theorem bang_z (v : List ZQ) (r : ℕ) : v[r]! = v.getD r 0 := by simp [List.getElem!_eq_getElem?_getD]; rfl
end Refine.GlazeLasting.Code
