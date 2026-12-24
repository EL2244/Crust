import Rust.Std.Models
/-! # The ends of slices, prefixes, and concat

The models of prefixes and suffixes hold for types on which == and != agree. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- core::slice::SlicePattern. -/
structure core.slice.SlicePattern (Self Self_Item : Type) where
  as_slice : Self → Result (Slice Self_Item)
def Slice.Insts.CoreSliceSlicePattern.as_slice {T : Type} (s : Slice T) : Result (Slice T) := ok s
namespace core.slice.Slice
variable {T : Type}
/-- The item at place i, if there is one, and how a new item goes back to that place. -/
def lend (s : Slice T) (i : Nat) : Option T × (Option T → Slice T) :=
  (s.val[i]?, fun y => match y with
    | some y => .from (s.val.set i y) (by rw [List.length_set]; exact s.property)
    | none => s)
def first_mut (s : Slice T) : Result (Option T × (Option T → Slice T)) := ok (lend s 0)
def last_mut (s : Slice T) : Result (Option T × (Option T → Slice T)) := ok (lend s (s.val.length - 1))
def split_last (s : Slice T) : Result (Option (T × Slice T)) :=
  ok (s.val.getLast?.map fun x => (x, _root_.Slice.part s 0 (s.val.length - 1)))
def first_chunk (N : Usize) (s : Slice T) : Result (Option (Std.Array T N)) :=
  ok (if h : 0 + N.val ≤ s.val.length then some (_root_.Slice.arrayAt s N 0 h) else none)
def last_chunk (N : Usize) (s : Slice T) : Result (Option (Std.Array T N)) :=
  ok (if h : N.val ≤ s.val.length then some (_root_.Slice.arrayAt s N (s.val.length - N.val) (by omega)) else none)
def split_last_chunk (N : Usize) (s : Slice T) : Result (Option (Slice T × Std.Array T N)) :=
  ok (if h : N.val ≤ s.val.length then
    some (_root_.Slice.part s 0 (s.val.length - N.val), _root_.Slice.arrayAt s N (s.val.length - N.val) (by omega))
  else none)
def starts_with (inst : core.cmp.PartialEq T T) (s p : Slice T) : Result Bool :=
  if p.val.length ≤ s.val.length then core.cmp.listEq inst p.val (s.val.take p.val.length) else ok false
def ends_with (inst : core.cmp.PartialEq T T) (s p : Slice T) : Result Bool :=
  if p.val.length ≤ s.val.length then core.cmp.listEq inst p.val (s.val.drop (s.val.length - p.val.length)) else ok false
def strip_prefix {P : Type} (pattern : _root_.core.slice.SlicePattern P T) (inst : core.cmp.PartialEq T T) (s : Slice T)
    (p : P) : Result (Option (Slice T)) := do
  let p ← pattern.as_slice p
  if p.val.length ≤ s.val.length then do
    let b ← core.cmp.listEq inst (s.val.take p.val.length) p.val
    ok (if b then some (_root_.Slice.part s p.val.length s.val.length) else none)
  else ok none
end core.slice.Slice
/-- alloc::slice::Concat. -/
structure alloc.slice.Concat (Self Item Self_Output : Type) where
  concat : Self → Result Self_Output
def alloc.slice.Slice.concat {T Item Out : Type} (inst : alloc.slice.Concat (Slice T) Item Out) (s : Slice T) :
    Result Out := inst.concat s
/-- Copies of the items of all parts, end to end. -/
def alloc.slice.joined {T V : Type} (c : core.clone.Clone T) (bo : core.borrow.Borrow V (Slice T)) : List V → Result (List T)
  | [] => ok []
  | x :: l => do
    let s ← bo.borrow x
    let s ← Slice.clone c.clone s
    let m ← alloc.slice.joined c bo l
    ok (s.val ++ m)
/-- concat fails where the length passes usize::MAX. Allocation succeeds. -/
def Slice.Insts.AllocSliceConcatTVec.concat {T V : Type} (c : core.clone.Clone T) (bo : core.borrow.Borrow V (Slice T))
    (s : Slice V) : Result (alloc.vec.Vec T) := do
  let m ← alloc.slice.joined c bo s.val
  (if h : m.length ≤ Usize.max then ok (.from m h) else fail .panic : Result (alloc.vec.Vec T))
