import Refine.Frazil.Proof.Tables.Laws.General
import Rust.Std.Spec
/-! # The written tables pass all tests -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil frazil.tables.data

@[step] theorem table_spec (bits : Usize) (cells : Slice (U64 × U8)) : table bits cells ⦃ T => read T = (bits.val, cells.val) ⦄ := by
  unfold table
  step*
  · exact fun _ _ => rfl
  · subst cells_post; rfl

theorem three_spec : three ⦃ k => k.rows.val.map (·.val) = [THREE_ROWS_1.val, THREE_ROWS_2.val] ∧
    k.cells.val.map read = [(47, THREE_CELLS_1.val), (58, THREE_CELLS_2.val)] ∧
    k.digits.val.map read = [(27, THREE_DIGIT_1.val), (32, THREE_DIGIT_2.val), (37, THREE_DIGIT_3.val)] ∧
    read k.top = (44, THREE_TOP.val) ⦄ := by
  unfold three
  step*
  simp [alloc.slice.Slice.into_vec, *]
theorem three_ok : AllOk .three THREE_ROWS_1.val THREE_ROWS_2.val (47, THREE_CELLS_1.val) (58, THREE_CELLS_2.val)
    [(27, THREE_DIGIT_1.val), (32, THREE_DIGIT_2.val), (37, THREE_DIGIT_3.val)] (44, THREE_TOP.val) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem two_spec : two ⦃ k => k.rows.val.map (·.val) = [TWO_ROWS_1.val, TWO_ROWS_2.val] ∧
    k.cells.val.map read = [(47, TWO_CELLS_1.val), (58, TWO_CELLS_2.val)] ∧
    k.digits.val.map read = [(27, TWO_DIGIT_1.val), (31, TWO_DIGIT_2.val), (35, TWO_DIGIT_3.val), (40, TWO_DIGIT_4.val)] ∧
    read k.top = (44, TWO_TOP.val) ⦄ := by
  unfold two
  step*
  simp [alloc.slice.Slice.into_vec, *]
theorem two_ok : AllOk .two TWO_ROWS_1.val TWO_ROWS_2.val (47, TWO_CELLS_1.val) (58, TWO_CELLS_2.val)
    [(27, TWO_DIGIT_1.val), (31, TWO_DIGIT_2.val), (35, TWO_DIGIT_3.val), (40, TWO_DIGIT_4.val)] (44, TWO_TOP.val) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem small_spec : small ⦃ k => k.rows.val.map (·.val) = [SMALL_ROWS_1.val, SMALL_ROWS_2.val] ∧
    k.cells.val.map read = [(46, SMALL_CELLS_1.val), (58, SMALL_CELLS_2.val)] ∧
    k.digits.val.map read = [(27, SMALL_DIGIT_1.val), (31, SMALL_DIGIT_2.val), (35, SMALL_DIGIT_3.val), (39, SMALL_DIGIT_4.val)] ∧
    read k.top = (44, SMALL_TOP.val) ⦄ := by
  unfold small
  step*
  simp [alloc.slice.Slice.into_vec, *]
theorem small_ok : AllOk .twoSmall SMALL_ROWS_1.val SMALL_ROWS_2.val (46, SMALL_CELLS_1.val) (58, SMALL_CELLS_2.val)
    [(27, SMALL_DIGIT_1.val), (31, SMALL_DIGIT_2.val), (35, SMALL_DIGIT_3.val), (39, SMALL_DIGIT_4.val)] (44, SMALL_TOP.val) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem laws_holds : Laws
  | .Three => spec_mono three_spec fun _ => laws_of three_ok
  | .Two => spec_mono two_spec fun _ => laws_of two_ok
  | .Small => spec_mono small_spec fun _ => laws_of small_ok

end Refine.Frazil.Tables.Proof
