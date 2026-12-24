-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::group::{moulin_majority::group::Group}::size]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.size (self : group.Group) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.old
  i + self.new

/-- [moulin_majority::group::{moulin_majority::group::Group}::point]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.point
  (self : group.Group) (place : Std.Usize) : Result Std.U8 := do
  let i := alloc.vec.Vec.len self.old
  if place < i
  then
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) 
      self.old place
  else
    let i1 ← group.Group.size self
    if place < i1
    then
      let i2 := alloc.vec.Vec.len self.old
      let i3 ← place - i2
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.joining i3
    else ok 0#u8

/-- [moulin_majority::group::{moulin_majority::group::Group}::number]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.number
  (self : group.Group) (place : Std.Usize) :
  Result (Array Std.U8 2#usize)
  := do
  let i ← group.Group.point self place
  let i1 ← lift (UScalar.cast .U16 i)
  let i2 := alloc.vec.Vec.len self.old
  let i3 ← if place < i2
           then ok 0#u16
           else ok 128#u16
  let number ← i1 + i3
  ok (core.num.U16.to_le_bytes number)

/-- [moulin_majority::group::{moulin_majority::group::Group}::rounders]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.rounders
  (self : group.Group) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← 2#usize * self.f
  let i1 ← i + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) self.holders { «end» := i1 }
  alloc.slice.Slice.to_vec core.clone.CloneUsize s

/-- [moulin_majority::group::span]: loop body 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.group.span_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i => let out1 ← alloc.vec.Vec.push out i
              ok (cont (iter1, out1))

/-- [moulin_majority::group::span]: loop 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop]
def _root_.moulin_majority.group.span_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => group.span_loop.body iter1 out1)
    (iter, out)

/-- [moulin_majority::group::span]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.span
  (a : Std.Usize) (b : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← b - a
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  group.span_loop { start := a, «end» := b } out

/-- [moulin_majority::group::{moulin_majority::group::Group}::olds]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.olds
  (self : group.Group) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.old
  group.span 0#usize i

/-- [moulin_majority::group::{moulin_majority::group::Group}::dealers]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.dealers
  (self : group.Group) : Result (alloc.vec.Vec Std.Usize) := do
  if self.new > 0#usize
  then group.Group.olds self
  else group.Group.rounders self

/-- [moulin_majority::group::without]: loop body 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.group.without_loop.body
  (list : Slice Std.Usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list i
    if i1 != place
    then
      let i2 ← Slice.index_usize list i
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority::group::without]: loop 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop]
def _root_.moulin_majority.group.without_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (place : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => group.without_loop.body list place iter1 out1)
    (iter, out)

/-- [moulin_majority::group::without]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.without
  (list : Slice Std.Usize) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len list
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len list
  group.without_loop { start := 0#usize, «end» := i1 } list place out

/-- [moulin_majority::group::position]: loop body 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.group.position_loop.body
  (list : Slice Std.Usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 ← Slice.index_usize list i
    if i1 = place
    then ok (cont (iter1, i))
    else ok (cont (iter1, «at»))

/-- [moulin_majority::group::position]: loop 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop]
def _root_.moulin_majority.group.position_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (place : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => group.position_loop.body list place iter1 at1)
    (iter, «at»)

/-- [moulin_majority::group::position]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.position
  (list : Slice Std.Usize) (place : Std.Usize) : Result Std.Usize := do
  let «at» := Slice.len list
  let i := Slice.len list
  group.position_loop { start := 0#usize, «end» := i } list place «at»

/-- [moulin_majority::group::has]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.has (list : Slice Std.Usize) (place : Std.Usize) : Result Bool := do
  let i ← group.position list place
  let i1 := Slice.len list
  ok (i < i1)

/-- [moulin_majority::group::{moulin_majority::group::Group}::partners]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.partners
  (self : group.Group) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let dealers ← group.Group.dealers self
  if self.k > 0#usize
  then
    let i ← group.Group.size self
    let v ← group.span 0#usize i
    let s := alloc.vec.Vec.deref v
    group.without s place
  else
    let s := alloc.vec.Vec.deref dealers
    let b ← group.has s place
    if b
    then
      let i ← group.Group.size self
      let v ← group.span 0#usize i
      let s1 := alloc.vec.Vec.deref v
      group.without s1 place
    else ok dealers

/-- [moulin_majority::group::{impl core::clone::Clone for moulin_majority::group::Kind}::clone]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Kind.Insts.CoreCloneClone.clone
  (self : group.Kind) : Result group.Kind := do
  ok self

/-- [moulin_majority::group::{impl core::clone::Clone for moulin_majority::group::Group}::clone]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.Insts.CoreCloneClone.clone
  (self : group.Group) : Result group.Group := do
  let k ← group.Kind.Insts.CoreCloneClone.clone self.kind
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.old
  let i ← lift (core.clone.impls.CloneUsize.clone self.new)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.new_f)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.k)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.holders
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.joining
  ok
    {
      kind := k,
      old := v,
      new := i,
      f := i1,
      new_f := i2,
      k := i3,
      holders := v1,
      joining := v2
    }

/-- [moulin_majority::group::{moulin_majority::group::Group}::part]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.part
  (self : group.Group) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← group.Group.number self place
  let i ← if self.new > 0#usize
          then ok 2#usize
          else ok 1#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := i }
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_majority::group::{impl core::cmp::PartialEq<moulin_majority::group::Kind> for moulin_majority::group::Kind}::eq]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : group.Kind) (other : group.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [moulin_majority::group::{moulin_majority::group::Group}::points]: loop body 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.group.Group.points_loop.body
  (self : group.Group) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize places i
    let i2 ← group.Group.point self i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [moulin_majority::group::{moulin_majority::group::Group}::points]: loop 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop]
def _root_.moulin_majority.group.Group.points_loop
  (iter : core.ops.range.Range Std.Usize) (self : group.Group)
  (places : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => group.Group.points_loop.body self places iter1 out1)
    (iter, out)

/-- [moulin_majority::group::{moulin_majority::group::Group}::points]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.points
  (self : group.Group) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len places
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len places
  group.Group.points_loop { start := 0#usize, «end» := i1 } self places out

/-- [moulin_majority::group::{moulin_majority::group::Group}::committed]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.committed (self : group.Group) : Result group.Group := do
  if self.k = 0#usize
  then group.Group.Insts.CoreCloneClone.clone self
  else
    let s := alloc.vec.Vec.deref self.holders
    let old ← group.Group.points self s
    let i := alloc.vec.Vec.len old
    let holders ← group.span 0#usize i
    ok
      {
        self
          with
          kind := group.Kind.Plain,
          old,
          new := 0#usize,
          new_f := 0#usize,
          k := 0#usize,
          holders,
          joining := (alloc.vec.Vec.new Std.U8)
      }

/-- [moulin_majority::group::{moulin_majority::group::Group}::weight]: loop body 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.group.Group.weight_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : group.Group) (places : Slice Std.Usize) (place : Std.Usize)
  («at» : F) (iter : core.ops.range.Range Std.Usize) (above : F) (below : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F × F) (F × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some i =>
    let i1 ← Slice.index_usize places i
    if i1 != place
    then
      let i2 ← Slice.index_usize places i
      let i3 ← group.Group.point self i2
      let i4 ← lift (UScalar.hcast .I64 i3)
      let point ← moulin_corefieldScalarInst.small i4
      let above1 ←
        moulin_corefieldScalarInst.coreopsarithMulInst.mul above point
      let t ← moulin_corefieldScalarInst.coreopsarithSubInst.sub point «at»
      let below1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul below t
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [moulin_majority::group::{moulin_majority::group::Group}::weight]: loop 0:
    Source: 'moulin/majority/src/group.rs' -/
@[rust_loop]
def _root_.moulin_majority.group.Group.weight_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (self : group.Group)
  (places : Slice Std.Usize) (place : Std.Usize) («at» : F) (above : F)
  (below : F) :
  Result (F × F)
  := do
  loop
    (fun (iter1, above1, below1) => group.Group.weight_loop.body
      moulin_corefieldScalarInst self places place «at» iter1 above1 below1)
    (iter, above, below)

/-- [moulin_majority::group::{moulin_majority::group::Group}::weight]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.weight
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : group.Group) (places : Slice Std.Usize) (place : Std.Usize) :
  Result F
  := do
  let b ← group.has places place
  if b
  then
    let i ← group.Group.point self place
    let i1 ← lift (UScalar.hcast .I64 i)
    let «at» ← moulin_corefieldScalarInst.small i1
    let above ← moulin_corefieldScalarInst.ONE
    let below ← moulin_corefieldScalarInst.ONE
    let i2 := Slice.len places
    let (above1, below1) ←
      group.Group.weight_loop moulin_corefieldScalarInst
        { start := 0#usize, «end» := i2 } self places place «at» above below
    let t ← moulin_corefieldScalarInst.inv below1
    moulin_corefieldScalarInst.coreopsarithMulInst.mul above1 t
  else moulin_corefieldScalarInst.ZERO

/-- [moulin_majority::group::{moulin_majority::group::Group}::news]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.news
  (self : group.Group) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.old
  let i1 ← group.Group.size self
  group.span i i1

/-- Trait implementation: [moulin_majority::group::{impl core::clone::Clone for moulin_majority::group::Kind}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
def _root_.moulin_majority.group.Kind.Insts.CoreCloneClone : core.clone.Clone group.Kind := {
  clone := group.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::group::{impl core::marker::Copy for moulin_majority::group::Kind}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
def _root_.moulin_majority.group.Kind.Insts.CoreMarkerCopy : core.marker.Copy group.Kind := {
  cloneInst := group.Kind.Insts.CoreCloneClone
}

/-- [moulin_majority::group::{impl core::fmt::Debug for moulin_majority::group::Kind}::fmt]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Kind.Insts.CoreFmtDebug.fmt
  (self : group.Kind) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | group.Kind.KeyGen => core.fmt.Formatter.write_str f (Rust.toStr "KeyGen")
  | group.Kind.Plain => core.fmt.Formatter.write_str f (Rust.toStr "Plain")
  | group.Kind.Reshare => core.fmt.Formatter.write_str f (Rust.toStr "Reshare")
  | group.Kind.Packed => core.fmt.Formatter.write_str f (Rust.toStr "Packed")

/-- Trait implementation: [moulin_majority::group::{impl core::fmt::Debug for moulin_majority::group::Kind}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
def _root_.moulin_majority.group.Kind.Insts.CoreFmtDebug : core.fmt.Debug group.Kind := {
  fmt := group.Kind.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [moulin_majority::group::{impl core::marker::StructuralPartialEq for moulin_majority::group::Kind}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
def _root_.moulin_majority.group.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq group.Kind := {
}

/-- Trait implementation: [moulin_majority::group::{impl core::cmp::PartialEq<moulin_majority::group::Kind> for moulin_majority::group::Kind}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
impl_def group.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq group.Kind
  group.Kind := {
  eq := group.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    group.Kind.Insts.CoreCmpPartialEqKind
}

/-- [moulin_majority::group::{impl core::cmp::Eq for moulin_majority::group::Kind}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : group.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::group::{impl core::cmp::Eq for moulin_majority::group::Kind}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
def _root_.moulin_majority.group.Kind.Insts.CoreCmpEq : core.cmp.Eq group.Kind := {
  partialEqInst := group.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := group.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_majority::group::{impl core::clone::Clone for moulin_majority::group::Group}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
def _root_.moulin_majority.group.Group.Insts.CoreCloneClone : core.clone.Clone group.Group := {
  clone := group.Group.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::group::{impl core::fmt::Debug for moulin_majority::group::Group}::fmt]:
    Source: 'moulin/majority/src/group.rs' -/
def _root_.moulin_majority.group.Group.Insts.CoreFmtDebug.fmt
  (self : group.Group) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ group.Kind.Insts.CoreFmtDebug self.kind
  let dyn1 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) self.old
  let dyn2 := Dyn.mk _ core.fmt.DebugUsize self.new
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.f
  let dyn4 := Dyn.mk _ core.fmt.DebugUsize self.new_f
  let dyn5 := Dyn.mk _ core.fmt.DebugUsize self.k
  let dyn6 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugUsize) self.holders
  let dyn7 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
      self.joining
  let values :=
    Array.to_slice
      (Array.make 8#usize [ dyn, dyn1, dyn2, dyn3, dyn4, dyn5, dyn6, dyn7 ])
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        Rust.toStr "kind", Rust.toStr "old", Rust.toStr "new", Rust.toStr "f", Rust.toStr "new_f", Rust.toStr
        "k", Rust.toStr "holders", Rust.toStr "joining"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Group") s values

/-- Trait implementation: [moulin_majority::group::{impl core::fmt::Debug for moulin_majority::group::Group}]
    Source: 'moulin/majority/src/group.rs' -/
@[reducible]
def _root_.moulin_majority.group.Group.Insts.CoreFmtDebug : core.fmt.Debug group.Group := {
  fmt := group.Group.Insts.CoreFmtDebug.fmt
}

end moulin_majority
