-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Lists
import Rust.RimeWider.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::family::random]:
    Source: 'rime-wider/src/family.rs' -/
def _root_.rime_wider.family.random
  (t : Std.U16) (n : Std.U16) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 102#u8, 97#u8, 109#u8, 105#u8, 108#u8, 121#u8
        ]))
  let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .U8 t)
  let i1 ← lift (UScalar.cast .U8 n)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head s1
  let i2 ← lift (UScalar.cast .U32 m)
  let a ← lift (core.num.U32.to_le_bytes i2)
  let s2 ← lift (Array.to_slice a)
  let head2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head1 s2
  let s3 := alloc.vec.Vec.deref head2
  let i3 ← n - t
  let i4 ← i3 + 1#u16
  labels.sets s3 n i4 m

/-- [rime_wider::family::holders]:
    Source: 'rime-wider/src/family.rs' -/
def _root_.rime_wider.family.holders (row : params.Row) : Result (alloc.vec.Vec Std.U64) := do
  if row.family = 0#usize
  then let i ← params.Row.g row
       lists.all row.n i
  else family.random row.t row.n row.family

/-- [rime_wider::family::sized]:
    Source: 'rime-wider/src/family.rs' -/
def _root_.rime_wider.family.sized
  (row : params.Row) (s : params.Size) : Result (alloc.vec.Vec Std.U64) := do
  if s.count = 0#usize
  then lists.all row.n s.size
  else
    let s1 ←
      lift (Array.to_slice
        (Array.make 17#usize [
          114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8,
          101#u8, 114#u8, 47#u8, 103#u8, 114#u8, 111#u8, 117#u8, 112#u8, 115#u8
          ]))
    let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let i ← lift (UScalar.cast .U8 row.t)
    let i1 ← lift (UScalar.cast .U8 row.n)
    let i2 ← lift (UScalar.cast .U8 s.size)
    let s2 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, i2 ]))
    let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head s2
    let i3 ← lift (UScalar.cast .U32 s.count)
    let a ← lift (core.num.U32.to_le_bytes i3)
    let s3 ← lift (Array.to_slice a)
    let head2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head1 s3
    let s4 := alloc.vec.Vec.deref head2
    labels.sets s4 row.n s.size s.count

/-- [rime_wider::family::all_sizes]: loop body 0:
    Source: 'rime-wider/src/family.rs' -/
@[rust_loop_body]
def _root_.rime_wider.family.all_sizes_loop.body
  (row : params.Row) (sizes : Slice params.Size)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let s ← Slice.index_usize sizes a
    let v ← family.sized row s
    let s1 := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
    ok (cont (iter1, out1))

/-- [rime_wider::family::all_sizes]: loop 0:
    Source: 'rime-wider/src/family.rs' -/
@[rust_loop]
def _root_.rime_wider.family.all_sizes_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (sizes : Slice params.Size) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => family.all_sizes_loop.body row sizes iter1 out1)
    (iter, out)

/-- [rime_wider::family::all_sizes]:
    Source: 'rime-wider/src/family.rs' -/
def _root_.rime_wider.family.all_sizes
  (row : params.Row) (sizes : Slice params.Size) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len sizes
  family.all_sizes_loop { start := 0#usize, «end» := i } row sizes
    (alloc.vec.Vec.new Std.U64)

/-- [rime_wider::family::groups]:
    Source: 'rime-wider/src/family.rs' -/
def _root_.rime_wider.family.groups (row : params.Row) : Result (alloc.vec.Vec Std.U64) := do
  match row.estimates with
  | params.Estimates.Every size _ => lists.all row.n size
  | params.Estimates.Family sizes _ =>
    let s := alloc.vec.Vec.deref sizes
    family.all_sizes row s

end rime_wider
