import Sylvanite.TCB.Lib.View
/-! The Aeneas models of slices and arrays do what TCB/Lib/Rust says. -/
open Aeneas Aeneas.Std Result core.slice.index core.ops.range

namespace Lib
variable {T U I O β : Type} {n : Usize}

def always {α : Type} (_ _ : α) : Prop := True
def pairVal (p : Slice T × Slice T) : List T × List T := (p.1.val, p.2.val)
def pairSameLen (p q : List T × List T) : Prop := sameLen p.1 q.1 ∧ sameLen p.2 q.2

/-- `==` and `!=` on the elements return f and its negation. -/
def Decides (c : core.cmp.PartialEq T U) (f : T → U → Bool) : Prop :=
  ∀ x y, c.eq x y = ok (f x y) ∧ c.ne x y = ok (!f x y)

/-- Indexing by I: s[i], s.get(i) and &mut s[i] lend the part that `ref` names. -/
structure Indexes (c : SliceIndex I (Slice T) O) (read : O → β) (same : β → β → Prop)
    (ref : List T → I → Option (Rust.Borrow β (List T))) : Prop where
  index : ∀ i s, Does (c.index i s) read ((ref s.val i).map (·.1))
  get : ∀ i s, Does (c.get i s) (Option.map read) (some ((ref s.val i).map (·.1)))
  index_mut : ∀ i s, DoesMut (c.index_mut i s) read Slice.val same (ref s.val i)
  length : ∀ l i v back v', ref l i = some (v, back) → same v' v → (back v').length = l.length

/-! ## Values -/

theorem slice_values : (∀ s t : Slice T, s.val = t.val → s = t) ∧
    ∀ l : List T, l.length ≤ Usize.max ↔ ∃ s : Slice T, s.val = l :=
  ⟨Slice.ext, fun l => ⟨fun h => ⟨.from l h, by simp⟩, fun ⟨s, h⟩ => h ▸ s.property⟩⟩

theorem array_values : (∀ a b : Std.Array T n, a.val = b.val → a = b) ∧
    ∀ l : List T, l.length = n.val ↔ ∃ a : Std.Array T n, a.val = l :=
  ⟨Std.Array.ext, fun l => ⟨fun h => ⟨.from l h, by simp⟩, fun ⟨s, h⟩ => h ▸ s.property⟩⟩

theorem slice_len (s : Slice T) : (Slice.len s).val = s.val.length := by simp
theorem array_empty : (Std.Array.empty T).val = [] := by simp [Std.Array.empty]
theorem array_make (l : List T) (h) : (Std.Array.make n l h).val = l := by simp [Std.Array.make]
theorem array_repeat (x : T) : (Std.Array.repeat n x).val = List.replicate n.val x := by simp [Std.Array.repeat]
theorem array_to_slice (a : Std.Array T n) : (Std.Array.to_slice a).val = a.val := by simp [Std.Array.to_slice]
theorem array_to_slice_mut (a : Std.Array T n) : (Std.Array.to_slice_mut a).1.val = a.val ∧
    ∀ s : Slice T, sameLen s.val a.val → ((Std.Array.to_slice_mut a).2 s).val = s.val := by
  refine ⟨by simp [Std.Array.to_slice_mut, Std.Array.to_slice], fun s h => ?_⟩
  have := a.property
  simp [Std.Array.to_slice_mut, Std.Array.from_slice, sameLen] at *
  simp [*]
/-- A string literal is its UTF-8 bytes. -/
theorem toStr_val (s : String) (h) :
    (Slice.val (toStr s h)).map (·.val) = s.toUTF8.toList.map (·.toNat) := by
  simp only [toStr, Slice.from_val, List.map_map]; rfl

/-! ## One element -/

theorem slice_index (s : Slice T) (i : Usize) : Does (Slice.index_usize s i) id (Rust.index s.val i.val) := by
  simp only [Slice.index_usize, Rust.index, Slice.getElem?_Usize_eq]
  cases s.val[i.val]? <;> simp [Does]

theorem slice_update (s : Slice T) (i : Usize) (x : T) :
    Does (Slice.update s i x) Slice.val (Rust.update s.val i.val x) := by
  simp only [Slice.update, Rust.update]
  by_cases h : i.val < s.val.length <;> simp [Does, h]

theorem slice_index_mut (s : Slice T) (i : Usize) :
    DoesMut (Slice.index_mut_usize s i) id Slice.val always (Rust.indexMut s.val i.val) := by
  simp only [Slice.index_mut_usize, Slice.index_usize, Rust.indexMut, Rust.index, Slice.getElem?_Usize_eq]
  cases s.val[i.val]? <;> simp [DoesMut]

theorem array_index (a : Std.Array T n) (i : Usize) : Does (Std.Array.index_usize a i) id (Rust.index a.val i.val) := by
  simp only [Std.Array.index_usize, Rust.index, Std.Array.getElem?_Usize_eq]
  cases a.val[i.val]? <;> simp [Does]

theorem array_update (a : Std.Array T n) (i : Usize) (x : T) :
    Does (Std.Array.update a i x) Std.Array.val (Rust.update a.val i.val x) := by
  simp only [Std.Array.update, Rust.update, Std.Array.getElem?_Usize_eq]
  by_cases h : i.val < a.val.length
  · rw [List.getElem?_eq_getElem h, if_pos h]; simp [Does]
  · rw [List.getElem?_eq_none (by omega), if_neg h]; simp [Does]

theorem array_index_mut (a : Std.Array T n) (i : Usize) :
    DoesMut (Std.Array.index_mut_usize a i) id Std.Array.val always (Rust.indexMut a.val i.val) := by
  simp only [Std.Array.index_mut_usize, Std.Array.index_usize, Rust.indexMut, Rust.index, Std.Array.getElem?_Usize_eq]
  cases a.val[i.val]? <;> simp [DoesMut]

/-! ## Kinds of index -/

private theorem slice_eq (l : List T) (i j : Nat) : l.slice i j = (l.take j).drop i := by
  simp [List.slice, List.drop_take]

private theorem setSlice_eq (l p : List T) (i : Nat) (h : i + p.length ≤ l.length) :
    l.setSlice! i p = Rust.splice l i p := by
  have : min p.length (l.length - i) = p.length := by omega
  simp [List.setSlice!, Rust.splice, this]

private theorem rangeMut_length (l : List T) (i j : Nat) (v back v')
    (h : Rust.rangeMut l i j = some (v, back)) (hs : sameLen v' v) : (back v').length = l.length := by
  simp only [Rust.rangeMut, Rust.range] at h
  split at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    simp [sameLen] at hs; simp [Rust.splice]; omega
  · simp at h

theorem indexes_usize : Indexes (SliceIndexUsizeSlice T) id always fun l i => Rust.indexMut l i.val where
  index i s := by
    have := slice_index s i
    simpa [Rust.indexMut, Function.comp_def] using this
  get i s := by simp [Does, Rust.indexMut, Rust.index, Function.comp_def]
  index_mut i s := slice_index_mut s i
  length l i v back v' h _ := by
    simp [Rust.indexMut] at h; obtain ⟨_, rfl⟩ := h; simp

theorem indexes_range : Indexes (SliceIndexRangeUsizeSlice T) Slice.val sameLen
    fun l r => Rust.rangeMut l r.start.val r.end.val where
  index r s := by
    simp only [SliceIndexRangeUsizeSlice.index, Rust.rangeMut, Rust.range, UScalar.le_equiv]
    split <;> simp [Does, slice_eq]
  get r s := by
    simp only [SliceIndexRangeUsizeSlice.get, Rust.rangeMut, Rust.range, UScalar.le_equiv]
    split <;> simp [Does, slice_eq]
  index_mut r s := by
    simp only [SliceIndexRangeUsizeSlice.index_mut, Rust.rangeMut, Rust.range, UScalar.le_equiv]
    split
    · refine ⟨_, _, rfl, by simp [slice_eq], fun a h => ?_⟩
      simp [sameLen] at h; simp; apply setSlice_eq; scalar_tac
    · simp [DoesMut]
  length l r := rangeMut_length l _ _

theorem indexes_rangeTo : Indexes (SliceIndexRangeToUsizeSlice T) Slice.val sameLen
    fun l r => Rust.rangeMut l 0 r.end.val where
  index r s := by
    simp only [SliceIndexRangeToUsizeSlice.index, Rust.rangeMut, Rust.range, Nat.zero_le, true_and]
    split <;> simp [Does, slice_eq]
  get r s := by
    simp only [SliceIndexRangeToUsizeSlice.get, Rust.rangeMut, Rust.range, Nat.zero_le, true_and]
    split <;> simp [Does, slice_eq]
  index_mut r s := by
    simp only [SliceIndexRangeToUsizeSlice.index_mut, Rust.rangeMut, Rust.range, Nat.zero_le, true_and]
    split
    · refine ⟨_, _, rfl, by simp [slice_eq], fun a h => ?_⟩
      simp [sameLen] at h; simp; apply setSlice_eq; scalar_tac
    · simp [DoesMut]
  length l r := rangeMut_length l _ _

theorem indexes_rangeFrom : Indexes (SliceIndexRangeFromUsizeSlice T) Slice.val sameLen
    fun l r => Rust.rangeMut l r.start.val l.length where
  index r s := by
    simp only [SliceIndexRangeFromUsizeSlice.index, Rust.rangeMut, Rust.range, Nat.le_refl, and_true]
    split <;> simp [Does, Slice.drop]
  get r s := by
    simp only [SliceIndexRangeFromUsizeSlice.get, Rust.rangeMut, Rust.range, Nat.le_refl, and_true]
    split <;> simp [Does, Slice.drop]
  index_mut r s := by
    simp only [SliceIndexRangeFromUsizeSlice.index_mut, Rust.rangeMut, Rust.range, Nat.le_refl, and_true]
    split
    · refine ⟨_, _, rfl, by simp [Slice.drop], fun a h => ?_⟩
      simp [sameLen] at h; simp; apply setSlice_eq; scalar_tac
    · simp [DoesMut]
  length l r := rangeMut_length l _ _

theorem indexes_rangeFull : Indexes (SliceIndexRangeFullSlice T) Slice.val sameLen
    fun l _ => Rust.rangeMut l 0 l.length where
  index r s := by simp [SliceIndexRangeFullSlice.index, Rust.rangeMut, Rust.range, Does]
  get r s := by simp [Rust.rangeMut, Rust.range, Does]
  index_mut r s := by
    simp only [SliceIndexRangeFullSlice.index_mut, Rust.rangeMut, Rust.range, Nat.zero_le, Nat.le_refl, and_self, if_true]
    refine ⟨_, _, rfl, by simp, fun a h => ?_⟩
    simp [sameLen] at h; simp [Rust.splice, h]
  length l r := rangeMut_length l _ _

/-! ## Indexing a slice or an array -/

section
variable {c : SliceIndex I (Slice T) O} {read : O → β} {same ref} (h : Indexes c read same ref)
include h

theorem slice_index_by (s : Slice T) (i : I) :
    Does (core.slice.index.Slice.index c s i) read ((ref s.val i).map (·.1)) := h.index i s
theorem slice_get (s : Slice T) (i : I) :
    Does (core.slice.Slice.get c s i) (Option.map read) (some ((ref s.val i).map (·.1))) := h.get i s
theorem slice_index_mut_by (s : Slice T) (i : I) :
    DoesMut (core.slice.index.Slice.index_mut c s i) read Slice.val same (ref s.val i) := h.index_mut i s

theorem array_index_by (a : Std.Array T n) (i : I) :
    Does (core.array.Array.index (core.ops.index.IndexSlice c) a i) read ((ref a.val i).map (·.1)) := by
  have := h.index i a.to_slice
  rwa [array_to_slice] at this

theorem array_index_mut_by (a : Std.Array T n) (i : I) :
    DoesMut (core.array.Array.index_mut (core.ops.index.IndexMutSlice c) a i) read Std.Array.val same (ref a.val i) := by
  have hm := h.index_mut i a.to_slice
  have hl := h.length a.val i
  rw [array_to_slice] at hm
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut]
  rcases hr : ref a.val i with _ | ⟨v, back⟩ <;> rw [hr] at hm
  · obtain ⟨e, he⟩ := hm; exact ⟨e, by simp [he]⟩
  · obtain ⟨x, f, he, hv, hb⟩ := hm
    refine ⟨x, fun o => Std.Array.from_slice a (f o), by simp [he], hv, fun o ho => ?_⟩
    have := hl v back _ hr ho
    rw [← hb o ho] at this ⊢
    simp [Std.Array.from_slice, this]
end

/-! ## Methods of slices -/

theorem slice_split_at (s : Slice T) (i : Usize) :
    Does (core.slice.Slice.split_at s i) pairVal (Rust.splitAt s.val i.val) := by
  simp only [core.slice.Slice.split_at, Rust.splitAt]
  split <;> simp [Does, pairVal, List.splitAt_eq]

theorem slice_split_at_mut (s : Slice T) (i : Usize) :
    DoesMut (core.slice.Slice.split_at_mut s i) pairVal Slice.val pairSameLen (Rust.splitAtMut s.val i.val) := by
  simp only [core.slice.Slice.split_at_mut, Rust.splitAtMut, Rust.splitAt]
  split
  · refine ⟨_, _, rfl, by simp [pairVal, List.splitAt_eq], fun a h => ?_⟩
    simp only [pairSameLen, sameLen, pairVal] at h
    rw [dif_pos (by simpa only [List.splitAt_eq] using h)]; simp [pairVal]
  · simp [DoesMut]

theorem slice_is_empty (s : Slice T) : core.slice.Slice.is_empty s = ok s.val.isEmpty := by
  cases h : s.val <;> simp [core.slice.Slice.is_empty, h]

theorem slice_reverse (s : Slice T) : (core.slice.Slice.reverse s).val = s.val.reverse := by
  simp [core.slice.Slice.reverse]

theorem slice_swap (s : Slice T) (i j : Usize) :
    Does (core.slice.Slice.swap s i j) Slice.val (Rust.swap s.val i.val j.val) := by
  simp only [core.slice.Slice.swap, Slice.index_usize, Slice.update, Rust.swap, Slice.getElem?_Usize_eq]
  by_cases hi : i.val < s.val.length <;> by_cases hj : j.val < s.val.length <;> simp [Does, hi, hj]

theorem slice_copy_from_slice (c : core.marker.Copy T) (s src : Slice T) :
    Does (core.slice.Slice.copy_from_slice c s src) Slice.val (Rust.copyFrom s.val src.val) := by
  simp only [core.slice.Slice.copy_from_slice, Rust.copyFrom, UScalar.eq_equiv, slice_len]
  split <;> simp [Does]

theorem mapM_ok {α γ : Type} (f : α → Result γ) (g : α → γ) (h : ∀ x, f x = ok (g x)) (l : List α) :
    List.mapM_with_length f l = ok ⟨l.map g, by simp⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_with_length, ih, h, bind_tc_ok]; rfl

theorem slice_fill {c : core.clone.Clone T} (h : Plain c) (s : Slice T) (x : T) :
    Does (core.slice.Slice.fill c s x) Slice.val (some (Rust.fill s.val x)) := by
  simp [core.slice.Slice.fill, mapM_ok _ (fun _ => x) fun _ => h.1 x, Does, Rust.fill, List.map_const']

theorem array_clone {c : core.clone.Clone T} (h : Plain c) :
    (∀ a : Std.Array T n, core.array.CloneArray.clone c a = ok a) ∧
    (∀ a b : Std.Array T n, core.array.CloneArray.clone_from c a b = ok b) ∧ Plain (core.clone.CloneArray n c) := by
  have : ∀ a : Std.Array T n, Std.Array.clone c.clone a = ok a := fun a => by
    simp [Std.Array.clone, List.clone, mapM_ok _ id h.1]
  exact ⟨this, fun _ => this, this, fun _ => this⟩

theorem array_copy {c : core.marker.Copy T} (h : Plain c.cloneInst) :
    Plain (Std.Array.Insts.CoreMarkerCopy n c).cloneInst := (array_clone h).2.2

/-! ## Equality -/

theorem all_zip {p : T × U → Result Bool} {f : T → U → Bool} (h : ∀ x y, p (x, y) = ok (f x y)) (s : List T) (t : List U) :
    (if s.length = t.length then List.allM p (s.zip t) else ok false) = ok (Rust.eqBy f s t) := by
  induction s generalizing t with
  | nil => cases t <;> simp [Rust.eqBy]; rfl
  | cons x s ih =>
    cases t with
    | nil => simp [Rust.eqBy]
    | cons y t =>
      have := ih t
      cases hf : f x y <;> by_cases hl : s.length = t.length <;> simp_all [Rust.eqBy]; rfl

theorem any_zip {p : T × U → Result Bool} {f : T → U → Bool} (h : ∀ x y, p (x, y) = ok (!f x y)) (s : List T) (t : List U) :
    (if s.length = t.length then List.anyM p (s.zip t) else ok true) = ok (!Rust.eqBy f s t) := by
  induction s generalizing t with
  | nil => cases t <;> simp [Rust.eqBy]; rfl
  | cons x s ih =>
    cases t with
    | nil => simp [Rust.eqBy]
    | cons y t =>
      have := ih t
      cases hf : f x y <;> by_cases hl : s.length = t.length <;> simp_all [Rust.eqBy]; rfl

theorem slice_eq_ne {c : core.cmp.PartialEq T U} {f} (h : Decides c f) (s : Slice T) (t : Slice U) :
    core.slice.cmp.PartialEqSlice.eq c s t = ok (Rust.eqBy f s.val t.val) ∧
    core.slice.cmp.PartialEqSlice.ne c s t = ok (!Rust.eqBy f s.val t.val) :=
  ⟨all_zip (fun x y => by simp [(h x y).2]) _ _, any_zip (fun x y => (h x y).2) _ _⟩

theorem array_eq_ne {c : core.cmp.PartialEq T U} {f} (h : Decides c f) (a : Std.Array T n) (b : Std.Array U n) :
    core.array.equality.PartialEqArray.eq c a b = ok (Rust.eqBy f a.val b.val) ∧
    core.array.equality.PartialEqArray.ne c a b = ok (!Rust.eqBy f a.val b.val) := by
  have : core.array.equality.PartialEqArray.eq c a b = ok (Rust.eqBy f a.val b.val) :=
    all_zip (fun x y => by simp [(h x y).2]) _ _
  simp [core.array.equality.PartialEqArray.ne, this]

/-- Rust compares y == x and the model x == y, hence the symmetry. -/
theorem slice_contains {c : core.cmp.PartialEq T T} {f} (h : Decides c f) (symm : ∀ x y, f x y = f y x) (s : Slice T) (x : T) :
    core.slice.Slice.contains c s x = ok (s.val.any fun y => f y x) := by
  simp only [core.slice.Slice.contains]
  induction s.val with
  | nil => rfl
  | cons y l ih => cases hf : f x y <;> simp_all [List.anyM, (h x y).1]; rfl

/-! ## From a slice to an array -/

/-- The elements of `Ok`, or none for `Err`. -/
def toArrayVal : core.result.Result (Std.Array T n) core.array.TryFromSliceError → Option (List T)
  | .Ok a => some a.val
  | .Err _ => none

/-- `Ok` with the same elements if the length is n, else `Err`. -/
theorem array_try_from (c : core.marker.Copy T) (s : Slice T) :
    Does (core.array.TryFromArrayCopySlice.try_from n c s) toArrayVal
      (some (if s.val.length = n.val then some s.val else none)) ∧
    Does (core.array.TryFromSharedArraySlice.try_from n s) toArrayVal
      (some (if s.val.length = n.val then some s.val else none)) := by
  simp only [core.array.TryFromArrayCopySlice.try_from, core.array.TryFromSharedArraySlice.try_from,
    UScalar.eq_equiv, slice_len]
  constructor <;> split <;> simp [Does, toArrayVal]

end Lib
