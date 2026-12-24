-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.Quorum
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::keeps]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.keeps
  (self : packed.shape.Shape) (place : Std.Usize) : Result Bool := do
  ok (place < self.w)

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::signers]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.signers
  (self : packed.shape.Shape) : Result (Slice Std.U8) := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
    self.parties { «end» := self.w }

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::parties]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.impl.parties
  (self : packed.shape.Shape) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.parties)

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::f]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.impl.f
  (self : packed.shape.Shape) : Result Std.Usize := do
  ok self.f

/-- [moulin_majority_full::packed::shape::is_zero_party]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.is_zero_party
  (count : Std.Usize) (f : Std.Usize) (place : Std.Usize) (g : Std.Usize) :
  Result Bool
  := do
  let i ← place + count
  let i1 ← g % count
  let i2 ← i - i1
  let i3 ← i2 % count
  ok (i3 < f)

/-- [moulin_majority_full::packed::shape::given_count]: loop body 0:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.shape.given_count_loop.body
  (count : Std.Usize) (f : Std.Usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let b ← packed.shape.is_zero_party count f place g
    if b
    then ok (cont (iter1, out))
    else let out1 ← out + 1#usize
         ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::shape::given_count]: loop 0:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.shape.given_count_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (f : Std.Usize)
  (place : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => packed.shape.given_count_loop.body count f place
      iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::shape::given_count]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.given_count
  (count : Std.Usize) (f : Std.Usize) (place : Std.Usize) (total : Std.Usize) :
  Result Std.Usize
  := do
  let i ← total / count
  let i1 ← count - f
  let out ← i * i1
  let i2 ← total % count
  packed.shape.given_count_loop { start := 0#usize, «end» := i2 } count f place
    out

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::of]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.of
  (quorum1 : quorum.Quorum) : Result packed.shape.Shape := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 quorum1.old
  ok { parties := v, f := quorum1.f, k := quorum1.k, w := quorum1.w }

/-- [moulin_majority_full::packed::shape::SLOTS_PAST]
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.packed.shape.SLOTS_PAST : Std.I64 := 128#i64

/-- [moulin_majority_full::packed::shape::slot_points]: loop body 0:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.shape.slot_points_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← lift (UScalar.hcast .I64 s)
    let i1 ← packed.shape.SLOTS_PAST + i
    let t ← fieldScalarInst.small i1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::shape::slot_points]: loop 0:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.shape.slot_points_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.shape.slot_points_loop.body fieldScalarInst
      iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::shape::slot_points]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.slot_points
  {F : Type} (fieldScalarInst : field.Scalar F) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F k
  let t ← fieldScalarInst.ZERO
  let out1 ← alloc.vec.Vec.push out t
  packed.shape.slot_points_loop fieldScalarInst
    { start := 1#usize, «end» := k } out1

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::slot_points]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.slot_points
  {F : Type} (fieldScalarInst : field.Scalar F) (self : packed.shape.Shape) :
  Result (alloc.vec.Vec F)
  := do
  packed.shape.slot_points fieldScalarInst self.k

/-- [moulin_majority_full::packed::shape::{impl core::clone::Clone for moulin_majority_full::packed::shape::Shape}::clone]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.Insts.CoreCloneClone.clone
  (self : packed.shape.Shape) : Result packed.shape.Shape := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.parties
  let i ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.k)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.w)
  ok { parties := v, f := i, k := i1, w := i2 }

/-- [moulin_majority_full::packed::shape::zero_parties]: loop body 0:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.shape.zero_parties_loop.body
  (parties : Slice Std.U8) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← g + j
    let i1 := Slice.len parties
    let i2 ← i % i1
    let i3 ← Slice.index_usize parties i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::shape::zero_parties]: loop 0:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.shape.zero_parties_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (g : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => packed.shape.zero_parties_loop.body parties g iter1
      out1)
    (iter, out)

/-- [moulin_majority_full::packed::shape::zero_parties]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.zero_parties
  (parties : Slice Std.U8) (f : Std.Usize) (g : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U8 f
  packed.shape.zero_parties_loop { start := 0#usize, «end» := f } parties g out

/-- [moulin_majority_full::packed::shape::packs]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.packs
  (m : Std.Usize) (f : Std.Usize) (t : Std.Usize) (k : Std.Usize)
  (w : Std.Usize) :
  Result Bool
  := do
  if k >= 2#usize
  then
    let i ← f + k
    let i1 ← i - 1#usize
    let i2 ← 2#usize * i1
    let i3 ← i2 + 1#usize
    if i3 <= m
    then if t <= w
         then ok (w <= m)
         else ok false
    else ok false
  else ok false

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::k]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.impl.k
  (self : packed.shape.Shape) : Result Std.Usize := do
  ok self.k

/-- [moulin_majority_full::packed::shape::{moulin_majority_full::packed::shape::Shape}::m]:
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
def _root_.moulin_majority_full.packed.shape.Shape.m (self : packed.shape.Shape) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.parties)

end moulin_majority_full
