import Refine.LargeEngine.Proof.Informs.Frames
import Refine.LargeEngine.Proof.Lanes
/-! # The word of a frame meets the extra columns -/
namespace Refine.LargeEngine.Proof
open Finset

/-- A matrix times its inverse, on columns of values. -/
theorem solves {M : Mat} {N : ℕ} [NeZero N] (h : IsUnit (M.modulo N)) (y : ℕ → ℤ) {r : ℕ} (hr : r < M.rows) :
    ((∑ u ∈ range M.rows, M.val r u * ∑ k ∈ range M.rows, (M.inverse N).val u k * y k : ℤ) : ZMod N) = y r := by
  have one := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  have e := congrFun (congrArg (·.mulVec fun k : Fin M.rows => (y k : ZMod N)) one) ⟨r, hr⟩
  simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at e
  rw [← e, Int.cast_sum, sum_range]
  refine sum_congr rfl fun u _ => ?_
  rw [Int.cast_mul, Int.cast_sum, sum_range]
  exact congrArg _ (sum_congr rfl fun k _ => by simp [Mat.inverse])

theorem meeting_holds : Meeting := by
  intro F ρ x values count inf y hy i
  have : NeZero (pub ρ) := ⟨(pub_pos ρ).ne'⟩
  obtain ⟨r, hr, e⟩ := List.getElem_of_mem hy
  rw [← List.getD_eq_getElem _ (0, 0)] at e
  have key := solves inf.unit (r := r) (hr := hr)
  simp only [Frame.square, e] at key
  by_cases c : F.Cover y.1
  · have lt : y.2 < (F.extra ρ).length := by
      have := (Informs.independentOf_sublist _).subset hy
      simp only [Frame.columns, List.mem_flatMap, List.mem_map, List.mem_range] at this
      obtain ⟨_, -, k, hk, rfl⟩ := this
      simpa [inf.length, Frame.unknown, c.1, unknowns] using hk
    simp only [Frame.row, c, if_true, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, lt] at key
    simp only [c, if_true]
    refine (key _).trans ?_
    simp only [e, c, if_true, Option.map_some, Option.getD_some, sub_zero]
  · simp only [Frame.row, c, if_false] at key
    simp only [c, if_false, Frame.complete, apply_val, times_val]
    rw [Int.cast_add, show (F.onColumns ρ (F.unknown ρ)).cols = (F.extra ρ).length from inf.length.symm]
    refine (congrArg _ (key _)).trans ?_
    simp only [e, c, if_false, Option.map_some, Option.getD_some, Int.cast_sub, add_sub_cancel]

end Refine.LargeEngine.Proof
