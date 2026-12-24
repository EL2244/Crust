import Sylvanite.TCB.Lib.Slices
/-! The Aeneas models of vectors do what TCB/Lib/Rust says. -/
open Aeneas Aeneas.Std Result core.slice.index
open alloc.vec (Vec)

namespace Lib
variable {T U I O β : Type} {n : Usize}

theorem vec_values : (∀ v w : Vec T, v.val = w.val → v = w) ∧
    ∀ l : List T, l.length ≤ Usize.max ↔ ∃ v : Vec T, v.val = l :=
  ⟨Vec.ext, fun l => ⟨fun h => ⟨.from l h, by simp⟩, fun ⟨s, h⟩ => h ▸ s.property⟩⟩

theorem vec_new : (Vec.new T).val = [] ∧ ∀ k, (Vec.with_capacity T k).val = [] := by simp [Vec.with_capacity]
theorem vec_len (v : Vec T) : (Vec.len v).val = v.val.length := by simp
theorem vec_deref (v : Vec T) : (Vec.deref v).val = v.val := by simp [Vec.deref]
theorem vec_deref_mut (v : Vec T) : (Vec.deref_mut v).1.val = v.val ∧ ∀ s, ((Vec.deref_mut v).2 s).val = s.val :=
  ⟨rfl, fun _ => rfl⟩
theorem vec_from_array (a : Std.Array T n) : Does (alloc.vec.FromVecArray.from a) Vec.val (some a.val) := by
  simp [alloc.vec.FromVecArray.from, Does]

theorem vec_push (v : Vec T) (x : T) : Does (Vec.push v x) Vec.val (Rust.append Usize.max v.val [x]) := by
  have : U32.max ≤ Usize.max := by scalar_tac
  simp only [Vec.push, Rust.append, List.length_singleton]
  by_cases h : v.val.length + 1 ≤ Usize.max
  · simp [Does, h]
  · rw [dif_neg (by simp; omega), if_neg h]; simp [Does]

section
variable {c : SliceIndex I (Slice T) O} {read : O → β} {same ref} (h : Indexes c read same ref)
include h

theorem vec_index (v : Vec T) (i : I) : Does (Vec.index c v i) read ((ref v.val i).map (·.1)) := h.index i v.slice

theorem vec_index_mut (v : Vec T) (i : I) : DoesMut (Vec.index_mut c v i) read Vec.val same (ref v.val i) := by
  have hm : DoesMut _ _ _ _ (ref v.val i) := h.index_mut i v.slice
  simp only [Vec.index_mut]
  rcases hr : ref v.val i with _ | ⟨x, back⟩ <;> rw [hr] at hm
  · obtain ⟨e, he⟩ := hm; exact ⟨e, by simp only [he, bind_tc_fail]⟩
  · obtain ⟨x, f, he, hv, hb⟩ := hm
    exact ⟨x, fun o => ⟨f o⟩, by simp only [he, bind_tc_ok]; rfl, hv, hb⟩
end

section
variable {c : core.clone.Clone T} (h : Plain c)
include h

private theorem slice_clone (s : Slice T) : Slice.clone c.clone s = ok s := by
  simp [Slice.clone, List.clone, mapM_ok _ id h.1]

theorem slice_to_vec (s : Slice T) : Does (alloc.slice.Slice.to_vec c s) Vec.val (some s.val) := by
  simp [alloc.slice.Slice.to_vec, slice_clone h, Does, Vec.val]

theorem vec_clone : (∀ v : Vec T, alloc.vec.CloneVec.clone c v = ok v) ∧ Plain (core.clone.CloneallocvecVec c) := by
  have : ∀ v : Vec T, alloc.vec.CloneVec.clone c v = ok v := fun v => by
    simp [alloc.vec.CloneVec.clone, slice_clone h]
  exact ⟨this, this, fun _ => this⟩

/-- vec![x; k] -/
theorem vec_from_elem (x : T) (k : Usize) :
    Does (alloc.vec.from_elem c x k) Vec.val (some (List.replicate k.val x)) := by
  simp [alloc.vec.from_elem, List.clone, mapM_ok _ id h.1, Does]

theorem vec_extend_from_slice (v : Vec T) (s : Slice T) :
    Does (Vec.extend_from_slice c v s) Vec.val (Rust.append Usize.max v.val s.val) := by
  simp only [Vec.extend_from_slice, Rust.append]
  split
  · have hc := slice_clone h s
    split <;> rename_i he <;> rw [hc, Result.match.ok] at he <;> cases he
    simp [Does]
  · simp [Does]

theorem vec_resize (v : Vec T) (k : Usize) (x : T) :
    Does (Vec.resize c v k x) Vec.val (some (Rust.resize v.val k.val x)) := by
  simp only [Vec.resize, h.1, bind_tc_ok]
  split <;> simp [Does, Rust.resize, List.resize]
end

theorem vec_eq_ne {c : core.cmp.PartialEq T U} {f} (h : Decides c f) (v : Vec T) (w : Vec U) :
    alloc.vec.partial_eq.PartialEqVec.eq c v w = ok (Rust.eqBy f v.val w.val) ∧
    alloc.vec.partial_eq.PartialEqVec.ne c v w = ok (!Rust.eqBy f v.val w.val) :=
  ⟨all_zip (fun x y => (h x y).1) _ _, any_zip (fun x y => (h x y).2) _ _⟩

/-- The trait records of vectors and arrays hold the functions described here and in TCB/Lib/Slices. -/
theorem records (c : SliceIndex I (Slice T) O) (d : core.ops.index.IndexMut (Slice T) I O) (e : core.cmp.PartialEq T U) :
    (Vec.Index c).index = Vec.index c ∧ (Vec.IndexMut c).index_mut = Vec.index_mut c ∧
    (core.ops.index.IndexArray (N := n) d.indexInst).index = core.array.Array.index d.indexInst ∧
    (core.ops.index.IndexMutArray (N := n) d).index_mut = core.array.Array.index_mut d ∧
    (core.cmp.PartialEqVec e).eq = alloc.vec.partial_eq.PartialEqVec.eq e ∧
    (core.cmp.PartialEqVec e).ne = alloc.vec.partial_eq.PartialEqVec.ne e ∧
    (core.convert.FromVecArray T n).from = alloc.vec.FromVecArray.from ∧
    (core.convert.TryFromSharedArraySliceTryFromSliceError T n).try_from =
      core.array.TryFromSharedArraySlice.try_from n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem array_as_ref (a : Std.Array T n) :
    Does (Std.Array.Insts.CoreConvertAsRefSlice.as_ref a) Slice.val (some a.val) ∧
    DoesMut (Std.Array.Insts.CoreConvertAsMutSlice.as_mut a) Slice.val Std.Array.val sameLen (some (a.val, id)) := by
  refine ⟨by simp [Std.Array.Insts.CoreConvertAsRefSlice.as_ref, Does], _, _, rfl, by simp, fun s h => ?_⟩
  have := a.property
  simp only [sameLen] at h
  rw [dif_pos (by simp only [Slice.length]; omega)]; simp

end Lib
