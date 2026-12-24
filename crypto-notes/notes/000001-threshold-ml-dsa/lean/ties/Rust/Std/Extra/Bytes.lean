import Rust.Std.Models
import Rust.Std.Extra.Bounds
/-! # The crate bytes: Bytes and BytesMut

A Bytes is the bytes that it shows, and a BytesMut the bytes that were written. The models leave out the sharing of
buffers: no modelled call sees it, and a slice keeps its whole buffer alive, so len bounds no memory. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- bytes::Bytes. -/
abbrev bytes.bytes.Bytes : Type := Slice U8
/-- bytes::BytesMut. -/
abbrev bytes.bytes_mut.BytesMut : Type := alloc.vec.Vec U8
/-- The order of a dictionary on lists of bytes. -/
def bytes.order : List U8 → List U8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: a, y :: b => (compare x.val y.val).then (bytes.order a b)
namespace bytes.bytes.Bytes
def new : Result Bytes := ok (.from [] (by simp))
def Insts.CoreDefaultDefault.default : Result Bytes := ok (.from [] (by simp))
def len (b : Bytes) : Result Usize := ok (Slice.len b)
def is_empty (b : Bytes) : Result Bool := ok b.val.isEmpty
def copy_from_slice (s : Slice U8) : Result Bytes := ok s
/-- The place at which a range begins. -/
def first : core.ops.range.Bound Usize → Nat
  | .Included n => n.val
  | .Excluded n => n.val + 1
  | .Unbounded => 0
/-- The place behind the end of a range, among len bytes. -/
def past (len : Nat) : core.ops.range.Bound Usize → Nat
  | .Included n => n.val + 1
  | .Excluded n => n.val
  | .Unbounded => len
/-- slice: the bytes of a range. It panics if the range runs backwards or passes the end. -/
def slice {R : Type} (inst : core.ops.range.RangeBounds R Usize) (b : Bytes) (r : R) : Result Bytes := do
  let i ← inst.start_bound r
  let j ← inst.end_bound r
  if first i ≤ past b.val.length j ∧ past b.val.length j ≤ b.val.length then
    ok (Slice.part b (first i) (past b.val.length j - first i))
  else fail .panic
/-- split_off: the bytes from place n, and those before it, which stay. -/
def split_off (b : Bytes) (n : Usize) : Result (Bytes × Bytes) :=
  if n.val ≤ b.val.length then ok (Slice.part b n.val b.val.length, Slice.part b 0 n.val) else fail .panic
/-- split_to: the bytes before place n, and those from it, which stay. -/
def split_to (b : Bytes) (n : Usize) : Result (Bytes × Bytes) :=
  if n.val ≤ b.val.length then ok (Slice.part b 0 n.val, Slice.part b n.val b.val.length) else fail .panic
def truncate (b : Bytes) (n : Usize) : Result Bytes := ok (Slice.part b 0 n.val)
def clear (_ : Bytes) : Result Bytes := ok (.from [] (by simp))
def Insts.CoreCloneClone.clone (b : Bytes) : Result Bytes := ok b
def Insts.CoreOpsDerefDerefSliceU8.deref (b : Bytes) : Result (Slice U8) := ok b
def Insts.CoreConvertAsRefSliceU8.as_ref (b : Bytes) : Result (Slice U8) := ok b
def Insts.CoreBorrowBorrowSliceU8.borrow (b : Bytes) : Result (Slice U8) := ok b
def Insts.CoreConvertFromVecU8.from (v : alloc.vec.Vec U8) : Result Bytes := ok v.slice
def Insts.CoreCmpPartialEqBytes.eq (a b : Bytes) : Result Bool := ok (decide (a.val = b.val))
def Insts.CoreCmpPartialEqSliceU8.eq (a : Bytes) (s : Slice U8) : Result Bool := ok (decide (a.val = s.val))
def Insts.CoreCmpPartialEqVecU8.eq (a : Bytes) (v : alloc.vec.Vec U8) : Result Bool := ok (decide (a.val = v.val))
def Insts.CoreCmpPartialEqSharedAT.eq {T : Type} (inst : core.cmp.PartialEq Bytes T) (a : Bytes) (x : T) :
    Result Bool := inst.eq a x
def Insts.CoreCmpEq.assert_fields_are_eq (_ : Bytes) : Result Unit := ok ()
def Insts.CoreCmpPartialOrdBytes.partial_cmp (a b : Bytes) : Result (Option Ordering) :=
  ok (some (_root_.bytes.order a.val b.val))
def Insts.CoreCmpOrd.cmp (a b : Bytes) : Result Ordering := ok (_root_.bytes.order a.val b.val)
end bytes.bytes.Bytes
def SliceU8.Insts.CoreCmpPartialEqBytes.eq (s : Slice U8) (b : bytes.bytes.Bytes) : Result Bool :=
  ok (decide (s.val = b.val))
def alloc.vec.VecU8.Insts.CoreCmpPartialEqBytes.eq (v : alloc.vec.Vec U8) (b : bytes.bytes.Bytes) : Result Bool :=
  ok (decide (v.val = b.val))
def alloc.vec.VecU8.Insts.CoreConvertFromBytes.from (b : bytes.bytes.Bytes) : Result (alloc.vec.Vec U8) := ok ⟨b⟩
namespace bytes.bytes_mut.BytesMut
def new : Result BytesMut := ok (alloc.vec.Vec.new U8)
/-- It panics above isize::MAX, and below the model takes the allocation to succeed. -/
def with_capacity (n : Usize) : Result BytesMut :=
  if 2 * n.val ≤ Usize.max then ok (alloc.vec.Vec.new U8) else fail .panic
def len (b : BytesMut) : Result Usize := ok (alloc.vec.Vec.len b)
def is_empty (b : BytesMut) : Result Bool := ok b.val.isEmpty
def freeze (b : BytesMut) : Result _root_.bytes.bytes.Bytes := ok b.slice
/-- It fails where the length passes usize::MAX. Allocation succeeds. -/
def extend_from_slice (b : BytesMut) (s : Slice U8) : Result BytesMut :=
  if h : (b.val ++ s.val).length ≤ Usize.max then ok (.from _ h) else fail .panic
def Insts.CoreOpsDerefDerefSliceU8.deref (b : BytesMut) : Result (Slice U8) := ok b.slice
def Insts.CoreConvertFromSharedASliceU8.from (s : Slice U8) : Result BytesMut := ok ⟨s⟩
end bytes.bytes_mut.BytesMut
