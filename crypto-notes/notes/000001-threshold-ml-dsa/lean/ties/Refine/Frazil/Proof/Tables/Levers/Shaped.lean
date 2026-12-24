import Refine.Frazil.Statement.Levers
import Refine.Frazil.Proof.Tables.Laws.General
import Rust.Std.Spec
/-! # The deeper tables as lists, and their shapes -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil frazil.tables.deeper
open frazil.tables.levers (Deeper)

/-- The own rows, the other halves, the deep rows, the bits and the cells of a part. -/
abbrev Listing := List U8 × List U8 × List U8 × ℕ × List (U64 × U8)
def listing (T : Deeper) : Listing := (T.own.val, T.halves.val, T.deep.val, T.cells.bits.val, T.cells.cells.val)

@[step] theorem part_spec (own halves deep : Slice U8) (bits : Usize) (cells : Slice (U64 × U8)) :
    part own halves deep bits cells ⦃ T => listing T = (own.val, halves.val, deep.val, bits.val, cells.val) ⦄ := by
  unfold part
  step*
  · exact fun _ _ => rfl
  · subst_vars; simp only [listing, *]; rfl

def wholeLists : List Listing := [(WHOLE_OWN_1.val, WHOLE_HALVES_1.val, WHOLE_DEEP_1.val, 51, WHOLE_CELLS_1.val),
  (WHOLE_OWN_2.val, WHOLE_HALVES_2.val, WHOLE_DEEP_2.val, 63, WHOLE_CELLS_2.val)]
def halfLists : List Listing := [(HALF_OWN_1.val, HALF_HALVES_1.val, HALF_DEEP_1.val, 51, HALF_CELLS_1.val),
  (HALF_OWN_2.val, HALF_HALVES_2.val, HALF_DEEP_2.val, 63, HALF_CELLS_2.val)]
def smallWholeLists : List Listing := [(SMALL_WHOLE_OWN_1.val, SMALL_WHOLE_HALVES_1.val, SMALL_WHOLE_DEEP_1.val, 51, SMALL_WHOLE_CELLS_1.val),
  (SMALL_WHOLE_OWN_2.val, SMALL_WHOLE_HALVES_2.val, SMALL_WHOLE_DEEP_2.val, 63, SMALL_WHOLE_CELLS_2.val)]
def smallHalfLists : List Listing := [(SMALL_HALF_OWN_1.val, SMALL_HALF_HALVES_1.val, SMALL_HALF_DEEP_1.val, 51, SMALL_HALF_CELLS_1.val),
  (SMALL_HALF_OWN_2.val, SMALL_HALF_HALVES_2.val, SMALL_HALF_DEEP_2.val, 63, SMALL_HALF_CELLS_2.val)]

theorem whole_spec : whole ⦃ D => D.val.map listing = wholeLists ⦄ := by
  unfold whole
  step*
  simp [wholeLists, *]
theorem half_spec : half ⦃ D => D.val.map listing = halfLists ⦄ := by
  unfold half
  step*
  simp [halfLists, *]
theorem small_whole_spec : small_whole ⦃ D => D.val.map listing = smallWholeLists ⦄ := by
  unfold small_whole
  step*
  simp [smallWholeLists, *]
theorem small_half_spec : small_half ⦃ D => D.val.map listing = smallHalfLists ⦄ := by
  unfold small_half
  step*
  simp [smallHalfLists, *]

/-- The tables are one of four written pairs. -/
theorem deeper_lists (row : profile.Row) (half : Bool) :
    tables.levers.tables row half ⦃ D => D.val.map listing ∈ [wholeLists, halfLists, smallWholeLists, smallHalfLists] ⦄ := by
  obtain ⟨b, e⟩ : ∃ b, profile.Row.Insts.CoreCmpPartialEqRow.eq row .Small = ok b := ⟨_, rfl⟩
  unfold tables.levers.tables
  rw [e, bind_tc_ok]
  split <;> split
  · exact spec_mono small_half_spec fun _ h => by simp [h]
  · exact spec_mono small_whole_spec fun _ h => by simp [h]
  · exact spec_mono half_spec fun _ h => by simp [h]
  · exact spec_mono whole_spec fun _ h => by simp [h]
/-- A test that all written parts pass holds of each part. -/
theorem deeper_all {P : ℕ → Listing → Prop} (h : ∀ l ∈ [wholeLists, halfLists, smallWholeLists, smallHalfLists], ∀ x ∈ l.zipIdx, P x.2 x.1)
    (row : profile.Row) (half : Bool) : tables.levers.tables row half ⦃ D => ∀ a, ∀ T ∈ D.val[a]?, P a (listing T) ⦄ :=
  spec_mono (deeper_lists row half) fun D m a T hT =>
    h _ m (listing T, a) (List.mk_mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, Option.mem_def.1 hT]; rfl))

/-- The test on shapes. -/
def ShapeOk (w t : ℕ) (x : Listing) : Prop := x.2.2.2.1 + 1 = t ∧ x.1.length = 2 ^ (w - 2) * 17 ∧ x.2.1.length = 17 ∧
  x.2.2.1.length = 2 ^ (w - 1) * (t - 17 + 1) ∧ x.2.2.2.2.length = 2 ^ w ∧ (x.2.2.2.2[0]!).2.val = 0 ∧
  (∀ y ∈ x.2.2.2.2, y.1.val < 2 ^ (t - 1) ∧ y.2.val < 2 ^ w) ∧ ∀ y ∈ x.1 ++ x.2.1 ++ x.2.2.1, y.val < 2 ^ w
instance (w t x) : Decidable (ShapeOk w t x) := by unfold ShapeOk; infer_instance
theorem shapes_ok : ∀ l ∈ [wholeLists, halfLists, smallWholeLists, smallHalfLists], ∀ x ∈ l.zipIdx, ShapeOk (4 + x.2) (52 + 12 * x.2) x.1 := by
  decide +kernel

/-- The clause of DeeperLaws on shapes. -/
theorem deeper_shaped (row : profile.Row) (half : Bool) : tables.levers.tables row half ⦃ D => ∀ a < 2, ∀ T ∈ D.val[a]?,
    FitDeeper T (4 + a) (52 + 12 * a) ∧ other T.cells 0 = 0 ∧ (∀ j < 2 ^ (4 + a), threshold T.cells j < 2 ^ (52 + 12 * a - 1)) ∧
      ∀ x ∈ T.own.val ++ T.halves.val ++ T.deep.val, x.val < 2 ^ (4 + a) ⦄ := by
  refine spec_mono (deeper_all (P := fun a x => ShapeOk (4 + a) (52 + 12 * a) x) shapes_ok row half) fun D h a ha T hT => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h a T hT
  dsimp only [listing] at h1 h2 h3 h4 h5 h6 h7 h8
  have cell (j : ℕ) (hj : j < 2 ^ (4 + a)) := h7 T.cells.cells.val[j]! (by rw [getElem!_pos _ j (by omega)]; exact List.getElem_mem _)
  exact ⟨⟨⟨by omega, by omega, h1⟩, ⟨h2, h3, by omega, by omega, by omega, by omega, h4⟩, ⟨⟨h5, by omega, by omega⟩, by omega,
    fun j hj => (cell j hj).2⟩⟩, h6, fun j hj => (cell j hj).1, h8⟩

end Refine.Frazil.Tables.Proof
