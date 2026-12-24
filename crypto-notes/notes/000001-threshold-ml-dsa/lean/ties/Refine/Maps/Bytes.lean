import Refine.Maps.Key
/-! # Bytes and BytesMut read as lists of bytes -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open bytes.bytes bytes.bytes_mut Rust

variable (b : Bytes)
@[step] theorem bytes_new_spec : Bytes.new ⦃ r => r.val = [] ⦄ := by simp [Bytes.new]
@[step] theorem bytes_default_spec : Bytes.Insts.CoreDefaultDefault.default ⦃ r => r.val = [] ⦄ := by
  simp [Bytes.Insts.CoreDefaultDefault.default]
@[step] theorem bytes_len_spec : Bytes.len b ⦃ r => r.val = b.val.length ⦄ := by simp [Bytes.len]
@[step] theorem bytes_is_empty_spec : Bytes.is_empty b ⦃ r => r = b.val.isEmpty ⦄ := by simp [Bytes.is_empty]
@[step] theorem bytes_copy_spec (s : Slice U8) : Bytes.copy_from_slice s ⦃ r => r = s ⦄ := by simp [Bytes.copy_from_slice]
@[step] theorem bytes_slice_between_spec (r : Std.core.ops.range.Range Usize) (h : r.start.val ≤ r.«end».val) (h' : r.«end».val ≤ b.val.length) :
    Bytes.slice ⟨_root_.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
      _root_.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound⟩ b r ⦃ s => s.val = (b.val.drop r.start.val).take (r.«end».val - r.start.val) ⦄ := by
  simp [Bytes.slice, _root_.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    _root_.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, Bytes.first, Bytes.past, *]
@[step] theorem bytes_slice_from_spec (r : Std.core.ops.range.RangeFrom Usize) (h : r.start.val ≤ b.val.length) :
    Bytes.slice ⟨_root_.core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
      _root_.core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound⟩ b r ⦃ s => s.val = b.val.drop r.start.val ⦄ := by
  simp [Bytes.slice, _root_.core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
    _root_.core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, Bytes.first, Bytes.past, *]
@[step] theorem bytes_slice_to_spec (r : Std.core.ops.range.RangeTo Usize) (h : r.«end».val ≤ b.val.length) :
    Bytes.slice ⟨_root_.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
      _root_.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound⟩ b r ⦃ s => s.val = b.val.take r.«end».val ⦄ := by
  simp [Bytes.slice, _root_.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
    _root_.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound, Bytes.first, Bytes.past, *]
@[step] theorem bytes_slice_full_spec (r : Std.core.ops.range.RangeFull)  :
    Bytes.slice ⟨_root_.core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound Usize,
      _root_.core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound Usize⟩ b r ⦃ s => s.val = b.val ⦄ := by
  simp [Bytes.slice, _root_.core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound,
    _root_.core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound, Bytes.first, Bytes.past, *]
@[step] theorem bytes_split_off_spec (n : Usize) (h : n.val ≤ b.val.length) :
    Bytes.split_off b n ⦃ r b' => r.val = b.val.drop n.val ∧ b'.val = b.val.take n.val ⦄ := by
  simp [Bytes.split_off, h, List.take_of_length_le]
@[step] theorem bytes_split_to_spec (n : Usize) (h : n.val ≤ b.val.length) :
    Bytes.split_to b n ⦃ r b' => r.val = b.val.take n.val ∧ b'.val = b.val.drop n.val ⦄ := by
  simp [Bytes.split_to, h, List.take_of_length_le]
@[step] theorem bytes_truncate_spec (n : Usize) : Bytes.truncate b n ⦃ r => r.val = b.val.take n.val ⦄ := by
  simp [Bytes.truncate]
@[step] theorem bytes_clear_spec : Bytes.clear b ⦃ r => r.val = [] ⦄ := by simp [Bytes.clear]
@[step] theorem bytes_clone_spec : Bytes.Insts.CoreCloneClone.clone b ⦃ r => r = b ⦄ := (spec_ok _).2 rfl
@[step] theorem bytes_deref_spec : Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b ⦃ r => r = b ⦄ := (spec_ok _).2 rfl
@[step] theorem bytes_as_ref_spec : Bytes.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ r => r = b ⦄ := (spec_ok _).2 rfl
@[step] theorem bytes_from_vec_spec (v : alloc.vec.Vec U8) :
    Bytes.Insts.CoreConvertFromVecU8.from v ⦃ r => r.val = v.val ⦄ := (spec_ok _).2 rfl
@[step] theorem vec_from_bytes_spec : alloc.vec.VecU8.Insts.CoreConvertFromBytes.from b ⦃ r => r.val = b.val ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem bytes_eq_spec (c : Bytes) : Bytes.Insts.CoreCmpPartialEqBytes.eq b c ⦃ r => r = decide (b.val = c.val) ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem bytes_eq_slice_spec (s : Slice U8) :
    Bytes.Insts.CoreCmpPartialEqSliceU8.eq b s ⦃ r => r = decide (b.val = s.val) ⦄ := (spec_ok _).2 rfl
@[step] theorem bytes_eq_vec_spec (v : alloc.vec.Vec U8) :
    Bytes.Insts.CoreCmpPartialEqVecU8.eq b v ⦃ r => r = decide (b.val = v.val) ⦄ := (spec_ok _).2 rfl
@[step] theorem slice_eq_bytes_spec (s : Slice U8) :
    SliceU8.Insts.CoreCmpPartialEqBytes.eq s b ⦃ r => r = decide (s.val = b.val) ⦄ := (spec_ok _).2 rfl
@[step] theorem vec_eq_bytes_spec (v : alloc.vec.Vec U8) :
    alloc.vec.VecU8.Insts.CoreCmpPartialEqBytes.eq v b ⦃ r => r = decide (v.val = b.val) ⦄ := (spec_ok _).2 rfl
instance {f} : Copies (⟨Bytes.Insts.CoreCloneClone.clone, f⟩ : core.clone.Clone Bytes) := ⟨fun _ => rfl⟩
/-- A crate's instance of == on Bytes meets Same by this. -/
theorem bytes_same (i : core.cmp.PartialEq Bytes Bytes) (h : i.eq = Bytes.Insts.CoreCmpPartialEqBytes.eq) : Same i :=
  ⟨fun a c => ⟨decide (a.val = c.val), by rw [h]; rfl, by simpa using ⟨Slice.ext a c, congrArg _⟩⟩⟩

variable (m : BytesMut)
@[step] theorem bytesMut_new_spec : BytesMut.new ⦃ r => r.val = [] ⦄ := by simp [BytesMut.new]
@[step] theorem bytesMut_with_capacity_spec (n : Usize) (h : 2 * n.val ≤ Usize.max) :
    BytesMut.with_capacity n ⦃ r => r.val = [] ⦄ := by simp [BytesMut.with_capacity, h]
@[step] theorem bytesMut_len_spec : BytesMut.len m ⦃ r => r.val = m.val.length ⦄ := by simp [BytesMut.len]
@[step] theorem bytesMut_is_empty_spec : BytesMut.is_empty m ⦃ r => r = m.val.isEmpty ⦄ := by simp [BytesMut.is_empty]
@[step] theorem bytesMut_freeze_spec : BytesMut.freeze m ⦃ r => r.val = m.val ⦄ := (spec_ok _).2 rfl
@[step] theorem bytesMut_extend_spec (s : Slice U8) (h : m.val.length + s.val.length ≤ Usize.max) :
    BytesMut.extend_from_slice m s ⦃ r => r.val = m.val ++ s.val ⦄ := by simp [BytesMut.extend_from_slice, h]
@[step] theorem bytesMut_deref_spec : BytesMut.Insts.CoreOpsDerefDerefSliceU8.deref m ⦃ r => r.val = m.val ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem bytesMut_from_spec (s : Slice U8) :
    BytesMut.Insts.CoreConvertFromSharedASliceU8.from s ⦃ r => r.val = s.val ⦄ := (spec_ok _).2 rfl

end Refine.Maps
