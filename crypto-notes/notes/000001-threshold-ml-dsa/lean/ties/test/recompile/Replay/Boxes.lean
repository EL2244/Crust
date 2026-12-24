import Replay.Words
import Rust.Std.Funs
/-! Faster forms of the operations on slices, arrays and vectors, each proved equal to the library's. -/
open Aeneas Aeneas.Std Result Error Aeneas.Data.ListN
open Aeneas.Std.alloc.vec (Vec)
universe u
namespace Replay
variable {α : Type u} {T : Type}

theorem lo_toNat {n : Nat} (h : n < 2 ^ 64) : (lo n).toNat = n := by
  simp only [lo, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
theorem lo_lt {i n : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) : lo i < lo n ↔ (lo i).toNat < n := by
  rw [UInt64.lt_iff_toNat_lt, lo_toNat hn]
theorem max_cases : (System.Platform.numBits = 32 ∧ Usize.max = 2 ^ 32 - 1) ∨ (System.Platform.numBits = 64 ∧ Usize.max = 2 ^ 64 - 1) := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
theorem max_lt : Usize.max < 2 ^ 64 := by rcases max_cases with h | h <;> omega
theorem usize_le (i : Usize) : i.val ≤ Usize.max := by scalar_tac
theorem usize_lt (i : Usize) : i.val < 2 ^ 64 := Nat.lt_of_le_of_lt (usize_le i) max_lt
theorem leng_lt (s : Slice α) : s.leng < 2 ^ 64 := Nat.lt_of_le_of_lt s.bound max_lt
theorem leng_bits (s : Slice α) : s.leng < 2 ^ UScalarTy.Usize.numBits := by
  have := s.bound
  rcases max_cases with h | h <;> simp only [UScalarTy.Usize_numBits_eq, h.1] <;> omega
theorem lo_lt_iff {i n : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) : lo i < lo n ↔ i < n := by
  rw [lo_lt hi hn, lo_toNat hi]
theorem val_length (s : Slice α) : s.val.length = s.leng := ListN_length _
theorem val_mk (n : Nat) (l : ListN α n) (b) : (⟨n, l, b⟩ : Slice α).val = l.toList := rfl
theorem val_eq (s : Slice α) : s.list.toList = s.val := rfl
theorem aval_mk {n : Usize} (l : ListN α n.val) : (⟨l⟩ : Std.Array α n).val = l.toList := rfl
theorem aval_eq {n : Usize} (a : Std.Array α n) : a.list.toList = a.val := rfl
theorem vval_mk (s : Slice α) : (⟨s⟩ : Vec α).val = s.val := rfl
theorem vval_eq (v : Vec α) : v.slice.val = v.val := rfl
theorem vval_length (v : Vec α) : v.val.length = v.slice.leng := ListN_length _
theorem get_eq {n : Nat} (l : ListN α n) (i : UInt64) (h) : l.toList[i.toNat]? = some (get l i h) := by
  rw [get, List.getElem?_eq_getElem]
theorem get_lo {n i : Nat} (l : ListN α n) (hi : i < 2 ^ 64) (h) : l.toList[i]? = some (get l (lo i) h) := by
  rw [← get_eq, lo_toNat hi]
theorem toList_set {n : Nat} (l : ListN α n) (i : UInt64) (h) (x : α) : (set l i h x).toList = l.toList.set i.toNat x := toList_ofList ..
theorem toList_push {n : Nat} (l : ListN α n) (x : α) : (push l x).toList = l.toList ++ [x] := toList_ofList ..
theorem toList_append {n m : Nat} (l : ListN α n) (r : ListN α m) : (append l r).toList = l.toList ++ r.toList := toList_ofList ..
theorem toList_window {n : Nat} (l : ListN α n) (a k : Nat) (h) : (window l a k h).toList = (l.toList.drop a).take k := toList_ofList ..
theorem toList_copy {n : Nat} (l : ListN α n) (a k : Nat) (h) : (copy l a k h).toList = (l.toList.drop a).take k := toList_ofList ..
theorem toList_shrink {n : Nat} (l : ListN α n) (k : Nat) (h) : (shrink l k h).toList = l.toList.take k := toList_ofList ..
theorem toList_blit {n k : Nat} (l : ListN α n) (a : Nat) (r : ListN α k) (h) :
    (blit l a r h).toList = l.toList.take a ++ r.toList ++ l.toList.drop (a + k) := toList_ofList ..
theorem toList_replicate (n : Nat) (x : α) : (replicate n x).toList = List.replicate n x := toList_ofList ..
theorem settle_eq {n : Nat} (l : ListN α n) : settle l = l := rfl

/-! ## Lengths -/
@[always_inline, inline] def slength (s : Slice α) : Nat := s.leng
@[always_inline, inline] def slen (s : Slice α) : Usize := Usize.ofNatCore s.leng (leng_bits s)
@[always_inline, inline] def vlength (v : Vec α) : Nat := v.slice.leng
@[always_inline, inline] def vlen (v : Vec α) : Usize := Usize.ofNatCore v.slice.leng (leng_bits v.slice)
@[always_inline, inline] def alength {n : Usize} (_ : Std.Array α n) : Nat := n.val
@[noinline] def snew (α : Type u) : Slice α := ⟨0, fromList [], by simp⟩
@[csimp] theorem slength_eq : @Slice.length = @slength := by funext α s; exact val_length s
@[csimp] theorem slen_eq : @Slice.len = @slen := by funext α s; simp only [Slice.len, slen, val_length]
@[csimp] theorem vlength_eq : @Vec.length = @vlength := by funext α v; exact vval_length v
@[csimp] theorem vlen_eq : @Vec.len = @vlen := by funext α v; simp only [Vec.len, vlen, vval_length]
@[csimp] theorem alength_eq : @Std.Array.length = @alength := by funext α n a; exact a.property
@[csimp] theorem snew_eq : @Slice.new = @snew := rfl
@[always_inline, inline] def sfrom (l : List α) (h : l.length ≤ Usize.max) : Slice α := ⟨l.length, fromList l, h⟩
@[always_inline, inline] def vempty (_ : Type) (v : Vec T) : Result Bool := ok (lo v.slice.leng == 0)
@[csimp] theorem vempty_eq : @alloc.vec.Vec.is_empty = @vempty := by
  funext T A v
  have h := lo_toNat (leng_lt v.slice)
  have e : (lo v.slice.leng == 0) = v.val.isEmpty := by
    rw [Bool.eq_iff_iff, beq_iff_eq, List.isEmpty_iff_length_eq_zero, vval_length, ← UInt64.toNat_inj, h]; rfl
  rw [vempty, e]; rfl
@[always_inline, inline] def vreserve (_ : Type) (v : Vec T) (n : Usize) : Result (Vec T) :=
  if v.slice.leng + n.val ≤ Usize.max then ok v else fail .panic
@[csimp] theorem vreserve_eq : @alloc.vec.Vec.reserve = @vreserve := by
  funext T A v n; simp only [alloc.vec.Vec.reserve, vreserve, vval_length]

/-! ## One place -/
@[always_inline, inline] def sindex (s : Slice α) (i : Usize) : Result α :=
  if h : lo i.val < lo s.leng then ok (get s.list (lo i.val) ((lo_lt (usize_lt i) (leng_lt s)).1 h)) else fail arrayOutOfBounds
@[always_inline, inline] def supdate (s : Slice α) (i : Usize) (x : α) : Result (Slice α) :=
  if h : lo i.val < lo s.leng then ok ⟨s.leng, set s.list (lo i.val) ((lo_lt (usize_lt i) (leng_lt s)).1 h) x, s.bound⟩
  else fail arrayOutOfBounds
@[always_inline, inline] def sset (s : Slice α) (i : Usize) (x : α) : Slice α :=
  if h : lo i.val < lo s.leng then ⟨s.leng, set s.list (lo i.val) ((lo_lt (usize_lt i) (leng_lt s)).1 h) x, s.bound⟩ else s
@[always_inline, inline] def sindexMut (s : Slice α) (i : Usize) : Result (α × (α → Slice α)) :=
  match s with
  | ⟨n, l, b⟩ =>
    if h : lo i.val < lo n then
      have h' := (lo_lt (usize_lt i) (leng_lt ⟨n, l, b⟩)).1 h
      match lend l (lo i.val) h' with
      | (x, l') => ok (x, fun y => ⟨n, set l' (lo i.val) h' y, b⟩)
    else fail arrayOutOfBounds
@[always_inline, inline] def aindex {n : Usize} (a : Std.Array α n) (i : Usize) : Result α :=
  if h : lo i.val < lo n.val then ok (get a.list (lo i.val) ((lo_lt (usize_lt i) (usize_lt n)).1 h)) else fail arrayOutOfBounds
@[always_inline, inline] def aupdate {n : Usize} (a : Std.Array α n) (i : Usize) (x : α) : Result (Std.Array α n) :=
  if h : lo i.val < lo n.val then ok ⟨set a.list (lo i.val) ((lo_lt (usize_lt i) (usize_lt n)).1 h) x⟩ else fail arrayOutOfBounds
@[always_inline, inline] def aset {n : Usize} (a : Std.Array α n) (i : Usize) (x : α) : Std.Array α n :=
  if h : lo i.val < lo n.val then ⟨set a.list (lo i.val) ((lo_lt (usize_lt i) (usize_lt n)).1 h) x⟩ else a
@[always_inline, inline] def aindexMut {n : Usize} (a : Std.Array α n) (i : Usize) : Result (α × (α → Std.Array α n)) :=
  if h : lo i.val < lo n.val then
    have h' := (lo_lt (usize_lt i) (usize_lt n)).1 h
    match lend a.list (lo i.val) h' with
    | (x, l') => ok (x, fun y => ⟨set l' (lo i.val) h' y⟩)
  else fail arrayOutOfBounds
theorem lo_lt_mask {n : Nat} (h : n ≤ Usize.max) : lo n < mask System.Platform.numBits ↔ n + 1 ≤ Usize.max := by
  have := max_lt
  rw [UInt64.lt_iff_toNat_lt, lo_toNat (by omega)]
  rcases max_cases with c | c
  · rw [c.1, c.2, show (mask 32).toNat = 2 ^ 32 - 1 by decide]; omega
  · rw [c.1, c.2, show (mask 64).toNat = 2 ^ 64 - 1 by decide]; omega
@[always_inline, inline] def vpush (v : Vec α) (x : α) : Result (Vec α) :=
  match v with
  | ⟨⟨n, l, b⟩⟩ => if h : lo n < mask System.Platform.numBits then ok ⟨⟨n + 1, push l x, (lo_lt_mask b).1 h⟩⟩ else fail maximumSizeExceeded
@[always_inline, inline] def sfirst (s : Slice T) : Result (Option T) :=
  if h : 0 < s.leng then ok (some (get s.list 0 h)) else ok none
@[csimp] theorem sindex_eq : @Slice.index_usize = @sindex := by
  funext α s i
  have e := lo_toNat (usize_lt i)
  unfold Slice.index_usize sindex
  rw [Slice.getElem?_Usize_eq]
  split_ifs with h
  · rw [show s.val[i.val]? = _ from get_lo s.list (usize_lt i) ((lo_lt (usize_lt i) (leng_lt s)).1 h)]
  · rw [lo_lt_iff (usize_lt i) (leng_lt s)] at h
    rw [List.getElem?_eq_none (by rw [val_length]; omega)]
@[csimp] theorem supdate_eq : @Slice.update = @supdate := by
  funext α s i x
  have e := lo_toNat (usize_lt i)
  unfold Slice.update supdate
  split_ifs with h
  · rw [show s.val[i.val]? = _ from get_lo s.list (usize_lt i) ((lo_lt (usize_lt i) (leng_lt s)).1 h)]
    exact congrArg ok (Slice.ext _ _ (by rw [Slice.from_val]; simp only [Slice.val, toList_set, e]))
  · rw [lo_lt_iff (usize_lt i) (leng_lt s)] at h
    rw [List.getElem?_eq_none (by rw [val_length]; omega)]
@[csimp] theorem sset_eq : @Slice.set = @sset := by
  funext α s i x
  have e := lo_toNat (usize_lt i)
  unfold Slice.set Slice.setAtNat sset
  apply Slice.ext
  rw [Slice.from_val]
  split_ifs with h
  · simp only [Slice.val, toList_set, e]
  · rw [lo_lt_iff (usize_lt i) (leng_lt s)] at h
    exact List.set_eq_of_length_le (by rw [val_length]; omega)
@[csimp] theorem sindexMut_eq : @Slice.index_mut_usize = @sindexMut := by
  funext α s i
  unfold Slice.index_mut_usize
  rw [sindex_eq, sset_eq]
  obtain ⟨n, l, b⟩ := s
  unfold sindex sindexMut
  dsimp only
  split_ifs with h
  · simp only [lend, bind_tc_ok]
    congr 2; funext y; rw [sset, dif_pos h]
  · simp only [bind_tc_fail]
@[csimp] theorem aindex_eq : @Std.Array.index_usize = @aindex := by
  funext α n s i
  have e := lo_toNat (usize_lt i)
  unfold Std.Array.index_usize aindex
  rw [Std.Array.getElem?_Usize_eq]
  split_ifs with h
  · rw [show s.val[i.val]? = _ from get_lo s.list (usize_lt i) ((lo_lt (usize_lt i) (usize_lt n)).1 h)]
  · rw [lo_lt_iff (usize_lt i) (usize_lt n)] at h
    rw [List.getElem?_eq_none (by rw [s.property]; omega)]
@[csimp] theorem aupdate_eq : @Std.Array.update = @aupdate := by
  funext α n s i x
  have e := lo_toNat (usize_lt i)
  unfold Std.Array.update aupdate
  rw [Std.Array.getElem?_Usize_eq]
  split_ifs with h
  · rw [show s.val[i.val]? = _ from get_lo s.list (usize_lt i) ((lo_lt (usize_lt i) (usize_lt n)).1 h)]
    exact congrArg ok (Std.Array.ext _ _ (by rw [Std.Array.from_val]; simp only [Std.Array.val, toList_set, e]))
  · rw [lo_lt_iff (usize_lt i) (usize_lt n)] at h
    rw [List.getElem?_eq_none (by rw [s.property]; omega)]
@[csimp] theorem aset_eq : @Std.Array.set = @aset := by
  funext α n s i x
  have e := lo_toNat (usize_lt i)
  unfold Std.Array.set aset
  apply Std.Array.ext
  rw [Std.Array.from_val]
  split_ifs with h
  · simp only [Std.Array.val, toList_set, e]
  · rw [lo_lt_iff (usize_lt i) (usize_lt n)] at h
    exact List.set_eq_of_length_le (by rw [s.property]; omega)
@[csimp] theorem aindexMut_eq : @Std.Array.index_mut_usize = @aindexMut := by
  funext α n s i
  unfold Std.Array.index_mut_usize
  rw [aindex_eq, aset_eq]
  unfold aindex aindexMut
  split_ifs with h
  · simp only [lend, bind_tc_ok]
    congr 2; funext y; rw [aset, dif_pos h]
  · simp only [bind_tc_fail]
@[csimp] theorem vpush_eq : @Vec.push = @vpush := by
  funext α v x
  obtain ⟨⟨n, l, b⟩⟩ := v
  have e : (⟨⟨n, l, b⟩⟩ : Vec α).val.length = n := ListN_length _
  have m : U32.max ≤ Usize.max := by rcases max_cases with c | c <;> rw [c.2, U32.max_eq] <;> omega
  unfold Vec.push vpush
  dsimp only
  split_ifs with h1 h2 h2
  · exact congrArg ok (Vec.ext _ _ (by rw [Vec.from_val]; simp only [Vec.val, Slice.val, toList_push, List.concat_eq_append]))
  · rw [lo_lt_mask b] at h2; rw [e] at h1; simp at h1; omega
  · rw [lo_lt_mask b] at h2; rw [e] at h1; simp at h1; omega
  · rfl
@[csimp] theorem sfirst_eq : @core.slice.Slice.first = @sfirst := by
  funext T s
  unfold core.slice.Slice.first sfirst
  rw [List.head?_eq_getElem?]
  split_ifs with h
  · exact congrArg ok (get_eq s.list 0 h)
  · rw [List.getElem?_eq_none (by rw [val_length]; omega)]

/-! ## Between the three types -/
@[always_inline, inline] def recast {n m : Nat} (l : ListN α n) (h : n = m) : ListN α m := cast (congrArg (ListN α) h) l
theorem toList_recast {n m : Nat} (l : ListN α n) (h : n = m) : (recast l h).toList = l.toList := by subst h; rfl
@[always_inline, inline] def toSlice {n : Usize} (a : Std.Array α n) : Slice α := ⟨n.val, a.list, usize_le n⟩
@[always_inline, inline] def fromSlice {n : Usize} (a : Std.Array α n) (s : Slice α) : Std.Array α n :=
  if h : s.leng = n.val then ⟨recast (settle s.list) h⟩ else a
@[always_inline, inline] def vderef (v : Vec T) : Slice T := v.slice
@[always_inline, inline] def arepeat (n : Usize) (x : α) : Std.Array α n := ⟨replicate n.val x⟩
@[inline] def tryCopy (N : Usize) (_ : core.marker.Copy T) (s : Slice T) :
    Result (core.result.Result (Std.Array T N) core.array.TryFromSliceError) :=
  if h : s.leng = N.val then ok (.Ok ⟨recast (settle s.list) h⟩) else ok (.Err ())
@[inline] def tryShared (N : Usize) (s : Slice T) : Result (core.result.Result (Std.Array T N) core.array.TryFromSliceError) :=
  if h : s.leng = N.val then ok (.Ok ⟨recast s.list h⟩) else ok (.Err ())
@[inline] def vecOfArray {N : Usize} (a : Std.Array T N) : Result (Vec T) := ok ⟨toSlice a⟩
@[inline] def copyFrom (_ : core.marker.Copy T) (s src : Slice T) : Result (Slice T) :=
  if s.leng = src.leng then ok src else fail panic
@[csimp] theorem toSlice_eq : @Std.Array.to_slice = @toSlice := by
  funext α n a; exact Slice.ext _ _ (Slice.from_val ..)
@[csimp] theorem fromSlice_eq : @Std.Array.from_slice = @fromSlice := by
  funext α n a s
  unfold Std.Array.from_slice fromSlice
  simp only [val_length]
  split_ifs with h
  · exact Std.Array.ext _ _ (by rw [Std.Array.from_val]; exact (toList_recast _ h).symm)
  · rfl
@[csimp] theorem vderef_eq : @alloc.vec.Vec.deref = @vderef := by
  funext T v; exact Slice.ext _ _ (Slice.from_val ..)
@[csimp] theorem arepeat_eq : @Std.Array.repeat = @arepeat := by
  funext α n x; exact Std.Array.ext _ _ ((Std.Array.from_val ..).trans (toList_replicate ..).symm)
@[csimp] theorem tryCopy_eq : @core.array.TryFromArrayCopySlice.try_from = @tryCopy := by
  funext T N c s
  unfold core.array.TryFromArrayCopySlice.try_from tryCopy
  simp only [Slice.length, val_length]
  split_ifs with h
  · exact congrArg (fun a => ok (core.result.Result.Ok a)) (Std.Array.ext _ _ (by rw [Std.Array.from_val]; exact (toList_recast _ h).symm))
  · rfl
@[csimp] theorem tryShared_eq : @core.array.TryFromSharedArraySlice.try_from = @tryShared := by
  funext T N s
  have e : s.len = N ↔ s.leng = N.val := by rw [← val_length]; constructor <;> intro h <;> scalar_tac
  unfold core.array.TryFromSharedArraySlice.try_from tryShared
  split_ifs with h1 h2 h2
  · exact congrArg (fun a => ok (core.result.Result.Ok a)) (Std.Array.ext _ _ (by rw [Std.Array.from_val]; exact (toList_recast _ h2).symm))
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl
@[csimp] theorem vecOfArray_eq : @alloc.vec.FromVecArray.from = @vecOfArray := by
  funext T N a; exact congrArg ok (Vec.ext _ _ (Vec.from_val ..))
@[csimp] theorem copyFrom_eq : @core.slice.Slice.copy_from_slice = @copyFrom := by
  funext T c s r
  have e : s.len = r.len ↔ s.leng = r.leng := by rw [← val_length, ← val_length]; constructor <;> intro h <;> scalar_tac
  unfold core.slice.Slice.copy_from_slice copyFrom
  simp only [e]

/-! ## Ranges -/
/-- The values from a to b as a window, or as a copy that is about to be written. -/
@[inline] def part (s : Slice T) (a b : Nat) (h : a ≤ b ∧ b ≤ s.leng) : Slice T := ⟨b - a, window s.list a (b - a) (by omega), by have := s.bound; omega⟩
@[inline] def partCopy (s : Slice T) (a b : Nat) (h : a ≤ b ∧ b ≤ s.leng) : Slice T := ⟨b - a, copy s.list a (b - a) (by omega), by have := s.bound; omega⟩
@[noinline] def backSlow (s : Slice T) (a : Nat) (r : Slice T) : Slice T := .from (List.setSlice! s.val a r.val) (by simp)
def back (s : Slice T) (a : Nat) (r : Slice T) : Slice T :=
  if h : a + r.leng ≤ s.leng then ⟨s.leng, blit s.list a r.list h, s.bound⟩ else backSlow s a r
@[inline] def rindex (r : core.ops.range.Range Usize) (s : Slice T) : Result (Slice T) :=
  if h : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.leng then ok (part s _ _ h) else fail panic
@[inline] def rindexMut (r : core.ops.range.Range Usize) (s : Slice T) : Result (Slice T × (Slice T → Slice T)) :=
  if h : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.leng then ok (partCopy s _ _ h, back s r.start.val) else fail panic
@[inline] def rget (r : core.ops.range.Range Usize) (s : Slice T) : Result (Option (Slice T)) :=
  if h : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.leng then ok (some (part s _ _ h)) else ok none
@[inline] def tindex (r : core.ops.range.RangeTo Usize) (s : Slice T) : Result (Slice T) :=
  if h : r.end.val ≤ s.leng then ok (part s 0 _ ⟨Nat.zero_le _, h⟩) else fail panic
@[inline] def tindexMut (r : core.ops.range.RangeTo Usize) (s : Slice T) : Result (Slice T × (Slice T → Slice T)) :=
  if h : r.end.val ≤ s.leng then ok (partCopy s 0 _ ⟨Nat.zero_le _, h⟩, back s 0) else fail panic
@[inline] def findex (r : core.ops.range.RangeFrom Usize) (s : Slice T) : Result (Slice T) :=
  if h : r.start.val ≤ s.leng then ok (part s _ _ ⟨h, Nat.le_refl _⟩) else fail undef
@[inline] def findexMut (r : core.ops.range.RangeFrom Usize) (s : Slice T) : Result (Slice T × (Slice T → Slice T)) :=
  if h : r.start.val ≤ s.leng then ok (partCopy s _ _ ⟨h, Nat.le_refl _⟩, back s r.start.val) else fail panic
@[inline] def splitAt (s : Slice T) (n : Usize) : Result (Slice T × Slice T) :=
  if h : n.val ≤ s.leng then ok (part s 0 _ ⟨Nat.zero_le _, h⟩, part s _ _ ⟨h, Nat.le_refl _⟩) else fail panic
def join (s : Slice T) (n : Nat) (p : Slice T × Slice T) : Slice T :=
  if h : p.1.leng = n ∧ p.2.leng = s.leng - n ∧ n ≤ s.leng then ⟨p.1.leng + p.2.leng, append p.1.list p.2.list, by have := s.bound; omega⟩ else s
@[inline] def splitAtMut (s : Slice T) (n : Usize) : Result ((Slice T × Slice T) × (Slice T × Slice T → Slice T)) :=
  if h : n.val ≤ s.leng then ok ((partCopy s 0 _ ⟨Nat.zero_le _, h⟩, partCopy s _ _ ⟨h, Nat.le_refl _⟩), join s n.val) else fail panic
def vtruncate (_ : Type) (v : Vec T) (n : Usize) : Result (Vec T) :=
  if h : n.val ≤ v.slice.leng then ok ⟨⟨n.val, shrink v.slice.list n.val h, usize_le n⟩⟩ else ok v
theorem part_val (s : Slice T) (a b : Nat) (h) : (part s a b h).val = s.val.slice a b := toList_window s.list a (b - a) (by omega)
theorem partCopy_val (s : Slice T) (a b : Nat) (h) : (partCopy s a b h).val = s.val.slice a b := toList_copy s.list a (b - a) (by omega)
theorem back_val (s : Slice T) (a : Nat) (r : Slice T) : (back s a r).val = List.setSlice! s.val a r.val := by
  unfold back
  split_ifs with h
  · have e : min r.val.length (s.val.length - a) = r.val.length := by rw [val_length, val_length]; omega
    rw [List.setSlice!]
    simp only [e, List.take_length]
    rw [val_length r]
    exact toList_blit s.list a r.list h
  · exact Slice.from_val ..
theorem from_part (s : Slice T) (a b : Nat) (h h') : Slice.from (s.val.slice a b) h' = part s a b h :=
  Slice.ext _ _ (by rw [Slice.from_val, part_val])
theorem from_partCopy (s : Slice T) (a b : Nat) (h h') : Slice.from (s.val.slice a b) h' = partCopy s a b h :=
  Slice.ext _ _ (by rw [Slice.from_val, partCopy_val])
theorem from_back (s : Slice T) (a : Nat) (r : Slice T) (h') : Slice.from (List.setSlice! s.val a r.val) h' = back s a r :=
  Slice.ext _ _ (by rw [Slice.from_val, back_val])
theorem slice_end (s : Slice T) (a : Nat) : s.val.slice a s.leng = s.val.drop a := by
  rw [List.slice, List.take_of_length_le (by rw [List.length_drop, val_length])]
theorem slice_start (s : Slice T) (b : Nat) : s.val.slice 0 b = s.val.take b := by simp [List.slice]
@[csimp] theorem rindex_eq : @core.slice.index.SliceIndexRangeUsizeSlice.index = @rindex := by
  funext T r s
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index rindex
  by_cases h : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.leng
  · rw [dif_pos h, if_pos ⟨h.1, by rw [Slice.length, val_length]; exact h.2⟩, from_part s _ _ h]
  · rw [dif_neg h, if_neg fun c => h ⟨c.1, by rw [← val_length]; exact c.2⟩]
@[csimp] theorem rindexMut_eq : @core.slice.index.SliceIndexRangeUsizeSlice.index_mut = @rindexMut := by
  funext T r s
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut rindexMut
  by_cases h : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.leng
  · rw [dif_pos h, if_pos ⟨h.1, by rw [Slice.length, val_length]; exact h.2⟩, from_partCopy s _ _ h]
    congr 2; funext x; exact from_back ..
  · rw [dif_neg h, if_neg fun c => h ⟨c.1, by rw [← val_length]; exact c.2⟩]
@[csimp] theorem rget_eq : @core.slice.index.SliceIndexRangeUsizeSlice.get = @rget := by
  funext T r s
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get rget
  by_cases h : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.leng
  · rw [dif_pos h, if_pos ⟨h.1, by rw [Slice.length, val_length]; exact h.2⟩, from_part s _ _ h]
  · rw [dif_neg h, if_neg fun c => h ⟨c.1, by rw [← val_length]; exact c.2⟩]
@[csimp] theorem tindex_eq : @core.slice.index.SliceIndexRangeToUsizeSlice.index = @tindex := by
  funext T r s
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index tindex
  by_cases h : r.end.val ≤ s.leng
  · rw [dif_pos h, if_pos (by rw [Slice.length, val_length]; exact h), from_part s _ _ ⟨Nat.zero_le _, h⟩]
  · rw [dif_neg h, if_neg fun c => h (by rw [← val_length]; exact c)]
@[csimp] theorem tindexMut_eq : @core.slice.index.SliceIndexRangeToUsizeSlice.index_mut = @tindexMut := by
  funext T r s
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut tindexMut
  by_cases h : r.end.val ≤ s.leng
  · rw [dif_pos h, if_pos (by rw [Slice.length, val_length]; exact h), from_partCopy s _ _ ⟨Nat.zero_le _, h⟩]
    congr 2; funext x; exact from_back ..
  · rw [dif_neg h, if_neg fun c => h (by rw [← val_length]; exact c)]
@[csimp] theorem findex_eq : @core.slice.index.SliceIndexRangeFromUsizeSlice.index = @findex := by
  funext T r s
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index findex
  by_cases h : r.start.val ≤ s.leng
  · rw [dif_pos h, if_pos (by rw [Slice.length, val_length]; exact h)]
    exact congrArg ok (Slice.ext _ _ (by rw [Slice.drop, Slice.from_val, part_val, slice_end]))
  · rw [dif_neg h, if_neg fun c => h (by rw [← val_length]; exact c)]
@[csimp] theorem findexMut_eq : @core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut = @findexMut := by
  funext T r s
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut findexMut
  by_cases h : r.start.val ≤ s.leng
  · rw [dif_pos h, if_pos (by rw [Slice.length, val_length]; exact h)]
    dsimp only
    congr 2
    · exact Slice.ext _ _ (by rw [Slice.drop, Slice.from_val, partCopy_val, slice_end])
    · funext x; exact from_back ..
  · rw [dif_neg h, if_neg fun c => h (by rw [← val_length]; exact c)]
@[csimp] theorem splitAt_eq : @core.slice.Slice.split_at = @splitAt := by
  funext T s n
  unfold core.slice.Slice.split_at splitAt
  by_cases h : n.val ≤ s.leng
  · rw [dif_pos h, dif_pos (by rw [Slice.length, val_length]; exact h)]
    dsimp only
    congr 2
    · exact Slice.ext _ _ (by rw [Slice.from_val, part_val, slice_start, List.splitAt_eq])
    · exact Slice.ext _ _ (by rw [Slice.from_val, part_val, slice_end, List.splitAt_eq])
  · rw [dif_neg h, dif_neg fun c => h (by rw [← val_length]; exact c)]
@[csimp] theorem splitAtMut_eq : @core.slice.Slice.split_at_mut = @splitAtMut := by
  funext T s n
  unfold core.slice.Slice.split_at_mut splitAtMut
  by_cases h : n.val ≤ s.leng
  · rw [dif_pos h, dif_pos (by rw [Slice.length, val_length]; exact h)]
    dsimp only
    congr 2
    · congr 1
      · exact Slice.ext _ _ (by rw [Slice.from_val, partCopy_val, slice_start, List.splitAt_eq])
      · exact Slice.ext _ _ (by rw [Slice.from_val, partCopy_val, slice_end, List.splitAt_eq])
    · funext p
      have e : (p.1.length = (s.val.splitAt n.val).1.length ∧ p.2.length = (s.val.splitAt n.val).2.length) ↔
          (p.1.leng = n.val ∧ p.2.leng = s.leng - n.val ∧ n.val ≤ s.leng) := by
        simp only [Slice.length, val_length, List.splitAt_eq, List.length_take, List.length_drop]; omega
      unfold join
      split_ifs with h1 h2 h2
      · exact Slice.ext _ _ (by rw [Slice.from_val]; exact (toList_append p.1.list p.2.list).symm)
      · exact absurd (e.1 h1) h2
      · exact absurd (e.2 h2) h1
      · rfl
  · rw [dif_neg h, dif_neg fun c => h (by rw [← val_length]; exact c)]
@[csimp] theorem vtruncate_eq : @alloc.vec.Vec.truncate = @vtruncate := by
  funext T A v n
  unfold alloc.vec.Vec.truncate vtruncate
  split_ifs with h
  · exact congrArg ok (Vec.ext _ _ (by rw [Vec.from_val]; exact (toList_shrink v.slice.list n.val h).symm))
  · exact congrArg ok (Vec.ext _ _ (by rw [Vec.from_val]; exact List.take_of_length_le (by rw [vval_length]; omega)))

/-! ## Whole lists -/
/-- Clones the first k values in place, from the last one down, as the library does. -/
@[specialize] def cloneDown {n : Nat} (hn : n < 2 ^ 64) (clone : α → Result α) (l : ListN α n) : (k : Nat) → k ≤ n → Result (ListN α n)
  | 0, _ => ok l
  | k + 1, h =>
    have h' : (lo k).toNat < n := by rw [lo_toNat (by omega)]; omega
    Std.bind (clone (get l (lo k) h')) fun y => cloneDown hn clone (set l (lo k) h' y) k (by omega)
@[inline] def sclone (clone : T → Result T) (s : Slice T) : Result (Slice T) :=
  Std.bind (cloneDown (leng_lt s) clone (settle s.list) s.leng (Nat.le_refl _)) fun l => ok ⟨s.leng, l, s.bound⟩
@[inline] def aclone {n : Usize} (clone : α → Result α) (a : Std.Array α n) : Result (Std.Array α n) :=
  Std.bind (cloneDown (usize_lt n) clone a.list n.val (Nat.le_refl _)) fun l => ok ⟨l⟩
@[inline] def fromElem (inst : core.clone.Clone T) (x : T) (n : Usize) : Result (Vec T) :=
  if n.val = 0 then ok ⟨snew T⟩ else Std.bind (inst.clone x) fun y => ok ⟨⟨n.val, replicate n.val y, usize_le n⟩⟩
@[inline] def extend (inst : core.clone.Clone T) (v : Vec T) (s : Slice T) : Result (Vec T) :=
  if h : v.slice.leng + s.leng ≤ Usize.max then
    Std.bind (cloneDown (leng_lt s) inst.clone s.list s.leng (Nat.le_refl _)) fun l => ok ⟨⟨v.slice.leng + s.leng, append v.slice.list l, h⟩⟩
  else fail panic
def resize (inst : core.clone.Clone T) (v : Vec T) (n : Usize) (x : T) : Result (Vec T) :=
  if h : n.val < v.slice.leng then ok ⟨⟨n.val, shrink v.slice.list n.val (by omega), usize_le n⟩⟩
  else Std.bind (inst.clone x) fun y =>
    ok ⟨⟨v.slice.leng + (n.val - v.slice.leng), append v.slice.list (replicate (n.val - v.slice.leng) y), by have := usize_le n; omega⟩⟩
theorem bind_assoc' {β γ : Type u} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    Std.bind (Std.bind x f) g = Std.bind x fun a => Std.bind (f a) g := bind_assoc_eq x f g
/-- The library's map on plain lists: the last value first. -/
def mapBack (f : α → Result α) : List α → Result (List α)
  | [] => ok []
  | a :: l => Std.bind (mapBack f l) fun r => Std.bind (f a) fun y => ok (y :: r)
theorem clone_back {γ : Type u} (f : α → Result α) : ∀ (l : List α) (g : List α → Result γ),
    Std.bind (List.clone f l) (fun r => g r.val) = Std.bind (mapBack f l) g
  | [], g => by
    show Std.bind (ok _) _ = Std.bind (ok _) _
    rw [bind_ok, bind_ok]
  | a :: l, g => by
    have ih := clone_back f l fun r => Std.bind (f a) fun y => g (y :: r)
    rw [mapBack, bind_assoc']
    simp only [bind_assoc', bind_ok]
    rw [← ih]
    show Std.bind (Std.bind (List.clone f l) _) _ = _
    rw [bind_assoc']
    congr 1; funext ⟨r, hr⟩
    show Std.bind (Std.bind (f a) _) _ = _
    rw [bind_assoc']
    congr 1; funext y
    exact bind_ok ..
theorem mapBack_snoc (f : α → Result α) (x : α) : ∀ l : List α,
    mapBack f (l ++ [x]) = Std.bind (f x) fun y => Std.bind (mapBack f l) fun r => ok (r ++ [y])
  | [] => by simp only [List.nil_append, mapBack, bind_ok]
  | a :: l => by simp only [List.cons_append, mapBack, mapBack_snoc f x l, bind_assoc', bind_ok]
theorem cloneDown_back {γ : Type u} {n : Nat} (hn : n < 2 ^ 64) (f : α → Result α) (g : List α → Result γ) :
    ∀ (k : Nat) (h : k ≤ n) (l : ListN α n),
    Std.bind (cloneDown hn f l k h) (fun r => g r.toList) = Std.bind (mapBack f (l.toList.take k)) fun r => g (r ++ l.toList.drop k)
  | 0, h, l => by simp only [cloneDown, List.take_zero, mapBack, bind_ok, List.nil_append, List.drop_zero]
  | k + 1, h, l => by
    have e : (lo k).toNat = k := lo_toNat (by omega)
    have len := ListN_length l
    have h' : (lo k).toNat < n := by omega
    have t : l.toList.take (k + 1) = l.toList.take k ++ [get l (lo k) h'] := by
      rw [List.take_add_one, get_lo l (by omega) h']; rfl
    rw [cloneDown, t, mapBack_snoc]
    simp only [bind_assoc', bind_ok]
    congr 1; funext y
    rw [cloneDown_back hn f g k (by omega), toList_set, e, List.take_set_of_le (Nat.le_refl k)]
    congr 1; funext r
    rw [List.append_assoc, List.drop_eq_getElem_cons (by rw [List.length_set]; omega), List.getElem_set_self,
      List.drop_set_of_lt (Nat.lt_succ_self k)]
    rfl
theorem clone_down {γ : Type u} {n : Nat} (hn : n < 2 ^ 64) (f : α → Result α) (g : List α → Result γ) (l : ListN α n) :
    Std.bind (List.clone f l.toList) (fun r => g r.val) = Std.bind (cloneDown hn f l n (Nat.le_refl _)) fun r => g r.toList := by
  have len := ListN_length l
  rw [clone_back, cloneDown_back, List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  simp only [List.append_nil]
theorem mapBack_replicate (f : α → Result α) (x : α) : ∀ n : Nat,
    mapBack f (List.replicate (n + 1) x) = Std.bind (f x) fun y => ok (List.replicate (n + 1) y)
  | 0 => by simp only [Nat.zero_add, List.replicate_one, mapBack, bind_ok]
  | n + 1 => by
    rw [List.replicate_succ, mapBack, mapBack_replicate f x n]
    cases f x with
    | ret y => simp only [bind_ok, List.replicate_succ]
    | vis i k => cases i; rw [show Result.vis _ k = Result.fail _ from congrArg _ (funext fun o => o.elim)]; simp only [bind_fail]
    | div => simp only [bind_div]
@[csimp] theorem sclone_eq : @Slice.clone = @sclone := by
  funext T f s
  have := clone_down (leng_lt s) f (fun l => if h : l.length ≤ Usize.max then ok (Slice.from l h) else fail panic) s.list
  refine Eq.trans ?_ (this.trans ?_)
  · show Std.bind _ _ = Std.bind _ _
    congr 1; funext r
    rw [dif_pos (by rw [r.property]; exact s.property)]
  · unfold sclone
    congr 1; funext r
    rw [dif_pos (by rw [ListN_length]; exact s.bound)]
    exact congrArg ok (Slice.ext _ _ (Slice.from_val ..))
@[csimp] theorem aclone_eq : @Std.Array.clone = @aclone := by
  funext α n f s
  have := clone_down (usize_lt n) f (fun l => if h : l.length = n.val then ok (Std.Array.from l h) else fail panic) s.list
  refine Eq.trans ?_ (this.trans ?_)
  · show Std.bind _ _ = Std.bind _ _
    congr 1; funext r
    rw [dif_pos (by rw [r.property]; exact s.property)]
  · unfold aclone
    congr 1; funext r
    rw [dif_pos (ListN_length r)]
    exact congrArg ok (Std.Array.ext _ _ (Std.Array.from_val ..))
@[csimp] theorem fromElem_eq : @alloc.vec.from_elem = @fromElem := by
  funext T inst x n
  have := clone_back inst.clone (List.replicate n.val x) fun l => if h : l.length ≤ Usize.max then ok (Vec.from l h) else fail panic
  refine Eq.trans ?_ (this.trans ?_)
  · show Std.bind _ _ = Std.bind _ _
    congr 1; funext r
    rw [dif_pos (by rw [r.property, List.length_replicate]; exact usize_le n)]
  · unfold fromElem
    split_ifs with h
    · rw [h, List.replicate_zero, mapBack, bind_ok, dif_pos (by simp)]
      exact congrArg ok (Vec.ext _ _ (Vec.from_val ..))
    · have e : List.replicate n.val x = List.replicate (n.val - 1 + 1) x := by rw [Nat.sub_add_cancel (by omega)]
      rw [e, mapBack_replicate, bind_assoc', Nat.sub_add_cancel (by omega)]
      congr 1; funext y
      rw [bind_ok, dif_pos (by rw [List.length_replicate]; exact usize_le n)]
      exact congrArg ok (Vec.ext _ _ ((Vec.from_val ..).trans (toList_replicate ..).symm))
@[csimp] theorem extend_eq : @alloc.vec.Vec.extend_from_slice = @extend := by
  funext T inst v s
  unfold alloc.vec.Vec.extend_from_slice extend
  by_cases h : v.slice.leng + s.leng ≤ Usize.max
  · rw [dif_pos h, dif_pos (by rw [Vec.length, Slice.length, vval_length, val_length]; exact h)]
    have c : Slice.clone inst.clone s = Std.bind (cloneDown (leng_lt s) inst.clone s.list s.leng (Nat.le_refl _)) fun l => ok ⟨s.leng, l, s.bound⟩ := by
      rw [sclone_eq]; rfl
    split
    · next s' h' =>
      rw [Result.match.isOk, c] at h'
      revert h'
      cases cloneDown (leng_lt s) inst.clone s.list s.leng (Nat.le_refl _) with
      | ret l =>
        intro h'
        rw [bind_ok] at h' ⊢
        obtain rfl := Result.ok_injective h'
        exact congrArg ok (Vec.ext _ _ ((Vec.from_val ..).trans (toList_append v.slice.list l).symm))
      | vis i k => intro h'; simp at h'
      | div => intro h'; simp at h'
    · next eff k h' =>
      rw [Result.match.isVis, c] at h'
      revert h'
      cases cloneDown (leng_lt s) inst.clone s.list s.leng (Nat.le_refl _) with
      | ret l => intro h'; simp at h'
      | vis i k' =>
        intro h'
        rw [bind_vis] at h' ⊢
        obtain rfl := Result.vis.injEq h'
        cases i
        exact congrArg _ (funext fun o => o.elim)
      | div => intro h'; simp at h'
    · next h' =>
      rw [Result.match.isDiv, c] at h'
      revert h'
      cases cloneDown (leng_lt s) inst.clone s.list s.leng (Nat.le_refl _) with
      | ret l => intro h'; simp at h'
      | vis i k' => intro h'; simp at h'
      | div => intro _; rw [bind_div]
  · rw [dif_neg h, dif_neg fun c => h (by rw [← vval_length, ← val_length]; exact c)]
@[csimp] theorem resize_eq : @alloc.vec.Vec.resize = @resize := by
  funext T inst v n x
  unfold alloc.vec.Vec.resize resize
  by_cases h : n.val < v.slice.leng
  · rw [dif_pos h, if_pos (by rw [Vec.length, vval_length]; exact h)]
    refine congrArg ok (Vec.ext _ _ ((Vec.from_val ..).trans (Eq.trans ?_ (toList_shrink v.slice.list n.val (by omega)).symm)))
    rw [List.resize, if_pos (Nat.zero_le _), vval_length, Nat.sub_eq_zero_of_le h.le, List.replicate_zero, List.append_nil]; rfl
  · rw [dif_neg h, if_neg fun c => h (by rw [← vval_length]; exact c)]
    show Std.bind _ _ = Std.bind _ _
    congr 1; funext y
    refine congrArg ok (Vec.ext _ _ ((Vec.from_val ..).trans (Eq.trans ?_ (toList_append v.slice.list _).symm)))
    rw [List.resize, if_pos (Nat.zero_le _), vval_length, List.take_of_length_le (by rw [vval_length]; omega), toList_replicate]; rfl
end Replay
