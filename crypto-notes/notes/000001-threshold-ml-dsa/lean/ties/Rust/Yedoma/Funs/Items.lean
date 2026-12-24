-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.MixedEq
import Rust.Yedoma.Funs.CoreSrcArrayEquality
import Rust.Yedoma.Funs.Profile
import Rust.Yedoma.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::items::{impl core::clone::Clone for yedoma::items::Name}::clone]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Name.Insts.CoreCloneClone.clone
  (self : items.Name) : Result items.Name := do
  ok self

/-- Trait implementation: [yedoma::items::{impl core::clone::Clone for yedoma::items::Name}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Name.Insts.CoreCloneClone : core.clone.Clone items.Name := {
  clone := items.Name.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::Copy for yedoma::items::Name}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Name.Insts.CoreMarkerCopy : core.marker.Copy items.Name := {
  cloneInst := items.Name.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::StructuralPartialEq for yedoma::items::Name}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Name.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Name := {
}

/-- [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Name> for yedoma::items::Name}::eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Name.Insts.CoreCmpPartialEqName.eq
  (self : items.Name) (other : items.Name) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.batch
      other.batch
  if b
  then ok (self.index = other.index)
  else ok false

/-- Trait implementation: [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Name> for yedoma::items::Name}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
impl_def items.Name.Insts.CoreCmpPartialEqName : core.cmp.PartialEq items.Name
  items.Name := {
  eq := items.Name.Insts.CoreCmpPartialEqName.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Name.Insts.CoreCmpPartialEqName
}

/-- [yedoma::items::{impl core::cmp::Eq for yedoma::items::Name}::assert_fields_are_eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Name.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Name) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::items::{impl core::cmp::Eq for yedoma::items::Name}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Name.Insts.CoreCmpEq : core.cmp.Eq items.Name := {
  partialEqInst := items.Name.Insts.CoreCmpPartialEqName
  assert_fields_are_eq := items.Name.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::items::{impl core::clone::Clone for yedoma::items::Origin}::clone]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Origin.Insts.CoreCloneClone.clone
  (self : items.Origin) : Result items.Origin := do
  ok self

/-- Trait implementation: [yedoma::items::{impl core::clone::Clone for yedoma::items::Origin}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Origin.Insts.CoreCloneClone : core.clone.Clone items.Origin := {
  clone := items.Origin.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::Copy for yedoma::items::Origin}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Origin.Insts.CoreMarkerCopy : core.marker.Copy items.Origin := {
  cloneInst := items.Origin.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::StructuralPartialEq for yedoma::items::Origin}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Origin.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Origin := {
}

/-- [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Origin> for yedoma::items::Origin}::eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Origin.Insts.CoreCmpPartialEqOrigin.eq
  (self : items.Origin) (other : items.Origin) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rid
      other.rid
  if b
  then
    if self.index = other.index
    then
      if self.preparers = other.preparers
      then ok (self.online = other.online)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Origin> for yedoma::items::Origin}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
impl_def items.Origin.Insts.CoreCmpPartialEqOrigin : core.cmp.PartialEq
  items.Origin items.Origin := {
  eq := items.Origin.Insts.CoreCmpPartialEqOrigin.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Origin.Insts.CoreCmpPartialEqOrigin
}

/-- [yedoma::items::{impl core::cmp::Eq for yedoma::items::Origin}::assert_fields_are_eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Origin.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Origin) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::items::{impl core::cmp::Eq for yedoma::items::Origin}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Origin.Insts.CoreCmpEq : core.cmp.Eq items.Origin := {
  partialEqInst := items.Origin.Insts.CoreCmpPartialEqOrigin
  assert_fields_are_eq := items.Origin.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Near}::drop]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Near.Insts.CoreOpsDropDrop.drop
  (self : items.Near) : Result items.Near := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.a
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.b
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.zeta
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.lambda
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.high
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.low
  ok
    {
      self
        with
        a := v, b := v1, zeta := v2, lambda := v3, high := v4, low := v5
    }

/-- Trait implementation: [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Near}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Near.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Near := {
  drop := items.Near.Insts.CoreOpsDropDrop.drop
}

/-- [yedoma::items::{impl core::clone::Clone for yedoma::items::New}::clone]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.New.Insts.CoreCloneClone.clone
  (self : items.New) : Result items.New := do
  ok self

/-- Trait implementation: [yedoma::items::{impl core::clone::Clone for yedoma::items::New}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.New.Insts.CoreCloneClone : core.clone.Clone items.New := {
  clone := items.New.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::Copy for yedoma::items::New}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.New.Insts.CoreMarkerCopy : core.marker.Copy items.New := {
  cloneInst := items.New.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::StructuralPartialEq for yedoma::items::New}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.New.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.New := {
}

/-- [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::New> for yedoma::items::New}::eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.New.Insts.CoreCmpPartialEqNew.eq
  (self : items.New) (other : items.New) : Result Bool := do
  if self.turn = other.turn
  then ok (self.slot = other.slot)
  else ok false

/-- Trait implementation: [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::New> for yedoma::items::New}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
impl_def items.New.Insts.CoreCmpPartialEqNew : core.cmp.PartialEq items.New
  items.New := {
  eq := items.New.Insts.CoreCmpPartialEqNew.eq
  ne := core.cmp.PartialEq.ne.trait_default items.New.Insts.CoreCmpPartialEqNew
}

/-- [yedoma::items::{impl core::cmp::Eq for yedoma::items::New}::assert_fields_are_eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.New.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.New) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::items::{impl core::cmp::Eq for yedoma::items::New}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.New.Insts.CoreCmpEq : core.cmp.Eq items.New := {
  partialEqInst := items.New.Insts.CoreCmpPartialEqNew
  assert_fields_are_eq := items.New.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Part}::drop]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Part.Insts.CoreOpsDropDrop.drop
  (self : items.Part) : Result items.Part := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.y
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.summands
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own
  ok { self with y := v, summands := v1, own := v2 }

/-- Trait implementation: [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Part}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Part.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Part := {
  drop := items.Part.Insts.CoreOpsDropDrop.drop
}

/-- [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Low}::drop]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Low.Insts.CoreOpsDropDrop.drop
  (self : items.Low) : Result items.Low := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.w1
  ok { self with w1 := v }

/-- Trait implementation: [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Low}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Low.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Low := {
  drop := items.Low.Insts.CoreOpsDropDrop.drop
}

/-- [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Gate}::drop]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Gate.Insts.CoreOpsDropDrop.drop
  (self : items.Gate) : Result items.Gate := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.m
  ok { self with m := v }

/-- Trait implementation: [yedoma::items::{impl core::ops::drop::Drop for yedoma::items::Gate}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Gate.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Gate := {
  drop := items.Gate.Insts.CoreOpsDropDrop.drop
}

/-- [yedoma::items::{impl core::clone::Clone for yedoma::items::Named}::clone]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Named.Insts.CoreCloneClone.clone
  (self : items.Named) : Result items.Named := do
  ok self

/-- Trait implementation: [yedoma::items::{impl core::clone::Clone for yedoma::items::Named}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Named.Insts.CoreCloneClone : core.clone.Clone items.Named := {
  clone := items.Named.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::Copy for yedoma::items::Named}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Named.Insts.CoreMarkerCopy : core.marker.Copy items.Named := {
  cloneInst := items.Named.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::StructuralPartialEq for yedoma::items::Named}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Named.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Named := {
}

/-- [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Named> for yedoma::items::Named}::eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Named.Insts.CoreCmpPartialEqNamed.eq
  (self : items.Named) (other : items.Named) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | items.Named.New __self_0 =>
      match other with
      | items.Named.New __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | items.Named.Carried _ => fail panic
    | items.Named.Carried __self_0 =>
      match other with
      | items.Named.New _ => fail panic
      | items.Named.Carried __arg1_0 =>
        items.Name.Insts.CoreCmpPartialEqName.eq __self_0 __arg1_0
  else ok false

/-- Trait implementation: [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Named> for yedoma::items::Named}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
impl_def items.Named.Insts.CoreCmpPartialEqNamed : core.cmp.PartialEq
  items.Named items.Named := {
  eq := items.Named.Insts.CoreCmpPartialEqNamed.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Named.Insts.CoreCmpPartialEqNamed
}

/-- [yedoma::items::{impl core::cmp::Eq for yedoma::items::Named}::assert_fields_are_eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Named.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Named) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::items::{impl core::cmp::Eq for yedoma::items::Named}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Named.Insts.CoreCmpEq : core.cmp.Eq items.Named := {
  partialEqInst := items.Named.Insts.CoreCmpPartialEqNamed
  assert_fields_are_eq := items.Named.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::items::{impl core::clone::Clone for yedoma::items::Order}::clone]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.Insts.CoreCloneClone.clone
  (self : items.Order) : Result items.Order := do
  let i ← lift (core.clone.impls.CloneU32.clone self.online)
  let v ← alloc.vec.CloneVec.clone items.New.Insts.CoreCloneClone self.kept
  let v1 ← alloc.vec.CloneVec.clone items.New.Insts.CoreCloneClone self.fresh
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 2#usize
      items.Named.Insts.CoreCloneClone) self.attempts
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.gates)
  ok { online := i, kept := v, fresh := v1, attempts := v2, gates := i1 }

/-- Trait implementation: [yedoma::items::{impl core::clone::Clone for yedoma::items::Order}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Order.Insts.CoreCloneClone : core.clone.Clone items.Order := {
  clone := items.Order.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::items::{impl core::marker::StructuralPartialEq for yedoma::items::Order}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Order.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Order := {
}

/-- [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Order> for yedoma::items::Order}::eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.Insts.CoreCmpPartialEqOrder.eq
  (self : items.Order) (other : items.Order) : Result Bool := do
  if self.online = other.online
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq items.New.Insts.CoreCmpPartialEqNew
        self.kept other.kept
    if b
    then
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.eq
          items.New.Insts.CoreCmpPartialEqNew self.fresh other.fresh
      if b1
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            (Array.Insts.CoreCmpPartialEqArray 2#usize
            items.Named.Insts.CoreCmpPartialEqNamed) self.attempts
            other.attempts
        if b2
        then ok (self.gates = other.gates)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [yedoma::items::{impl core::cmp::PartialEq<yedoma::items::Order> for yedoma::items::Order}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
impl_def items.Order.Insts.CoreCmpPartialEqOrder : core.cmp.PartialEq
  items.Order items.Order := {
  eq := items.Order.Insts.CoreCmpPartialEqOrder.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Order.Insts.CoreCmpPartialEqOrder
}

/-- [yedoma::items::{impl core::cmp::Eq for yedoma::items::Order}::assert_fields_are_eq]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Order) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::items::{impl core::cmp::Eq for yedoma::items::Order}]
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.Order.Insts.CoreCmpEq : core.cmp.Eq items.Order := {
  partialEqInst := items.Order.Insts.CoreCmpPartialEqOrder
  assert_fields_are_eq := items.Order.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::items::SIDES]
    Source: 'yedoma/src/items.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.items.SIDES : Array profile.Kind 2#usize :=
  Array.make 2#usize [ profile.Kind.Kept, profile.Kind.Fresh ]

/-- [yedoma::items::place]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.place_loop.body
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len list
    if out = i1
    then
      let a ← Slice.index_usize list i
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a x
      if b
      then ok (cont (iter1, i))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [yedoma::items::place]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.place_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => items.place_loop.body list x iter1 out1)
    (iter, out)

/-- [yedoma::items::place]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.place
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  let out := Slice.len list
  let i := Slice.len list
  items.place_loop { start := 0#usize, «end» := i } list x out

/-- [yedoma::items::put_digests]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.put_digests_loop.body
  (list : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize list i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [yedoma::items::put_digests]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.put_digests_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (list : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.put_digests_loop.body list iter1 out1)
    (iter, out)

/-- [yedoma::items::put_digests]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.put_digests
  (out : alloc.vec.Vec Std.U8) (list : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len list
  items.put_digests_loop { start := 0#usize, «end» := i } out list

/-- [yedoma::items::put_new]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.put_new_loop.body
  (list : Slice items.New) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize list i
    let i1 ← lift (UScalar.cast .U8 n.turn)
    let n1 ← Slice.index_usize list i
    let i2 ← lift (UScalar.cast .U8 n1.slot)
    let s ← lift (Array.to_slice (Array.make 2#usize [ i1, i2 ]))
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [yedoma::items::put_new]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.put_new_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (list : Slice items.New) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.put_new_loop.body list iter1 out1)
    (iter, out)

/-- [yedoma::items::put_new]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.put_new
  (out : alloc.vec.Vec Std.U8) (list : Slice items.New) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len list
  items.put_new_loop { start := 0#usize, «end» := i } out list

/-- [yedoma::items::entry]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.entry
  (named : items.Named) (batches : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 3#usize)
  := do
  let («from», index) ←
    match named with
    | items.Named.New x => ok (0#usize, x)
    | items.Named.Carried «name» =>
      do
      let i ← items.place batches «name».batch
      let i1 ← i + 1#usize
      ok (i1, «name».index)
  let i ← lift (UScalar.cast .U8 «from»)
  let i1 ← lift (UScalar.cast .U8 index)
  let i2 ← index >>> 8#i32
  let i3 ← lift (UScalar.cast .U8 i2)
  ok (Array.make 3#usize [ i, i1, i3 ])

/-- [yedoma::items::take_new]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.take_new_loop.body
  (body : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec items.New) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.New)) (alloc.vec.Vec items.New))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← «at» + i1
    let i3 ← Slice.index_usize body i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← 2#usize * i
    let i6 ← «at» + i5
    let i7 ← i6 + 1#usize
    let i8 ← Slice.index_usize body i7
    let i9 ← lift (UScalar.cast .Usize i8)
    let out1 ← alloc.vec.Vec.push out ({ turn := i4, slot := i9 } : items.New)
    ok (cont (iter1, out1))

/-- [yedoma::items::take_new]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.take_new_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec items.New) :
  Result (alloc.vec.Vec items.New)
  := do
  loop
    (fun (iter1, out1) => items.take_new_loop.body body «at» iter1 out1)
    (iter, out)

/-- [yedoma::items::take_new]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.take_new
  (body : Slice Std.U8) («at» : Std.Usize) (count1 : Std.Usize) :
  Result (alloc.vec.Vec items.New)
  := do
  let out := alloc.vec.Vec.with_capacity items.New count1
  items.take_new_loop { start := 0#usize, «end» := count1 } body «at» out

/-- [yedoma::items::take_named]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.take_named
  (body : Slice Std.U8) («at» : Std.Usize) (new : Std.Usize) :
  Result (items.Named × Bool)
  := do
  let i ← Slice.index_usize body «at»
  let b ← lift (UScalar.cast .Usize i)
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize body i1
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← «at» + 2#usize
  let i5 ← Slice.index_usize body i4
  let i6 ← lift (UScalar.cast .Usize i5)
  let i7 ← 256#usize * i6
  let index ← i3 + i7
  let i8 ← Slice.index_usize body 8#usize
  let listed ← lift (UScalar.cast .Usize i8)
  if b = 0#usize
  then
    if b = 0#usize
    then ok (items.Named.New index, decide (index < new))
    else ok (items.Named.New index, false)
  else
    if b > listed
    then
      if b = 0#usize
      then ok (items.Named.New index, decide (index < new))
      else ok (items.Named.New index, false)
    else
      let a := Array.repeat 64#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let i9 ← b - 1#usize
      let i10 ← 64#usize * i9
      let i11 ← 9#usize + i10
      let i12 ← 64#usize * b
      let i13 ← 9#usize + i12
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
          { start := i11, «end» := i13 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let i14 ← 4#usize * profile.MOST
      ok (items.Named.Carried { batch := a1, index }, decide (index < i14))

/-- [yedoma::items::take_attempts]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.take_attempts_loop.body
  (body : Slice Std.U8) («at» : Std.Usize) (new : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array items.Named 2#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    items.Named 2#usize)) × Bool) ((alloc.vec.Vec (Array items.Named 2#usize))
    × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some k =>
    let i ← 6#usize * k
    let i1 ← «at» + i
    let i2 ← Array.index_usize new 0#usize
    let kept ← items.take_named body i1 i2
    let i3 ← 6#usize * k
    let i4 ← «at» + i3
    let i5 ← i4 + 3#usize
    let i6 ← Array.index_usize new 1#usize
    let fresh ← items.take_named body i5 i6
    let (n, b) := kept
    let ((n1, _), b1) ←
      if b
      then let (_, b2) := fresh
           ok (fresh, b2)
      else ok (fresh, false)
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ n, n1 ] : Array items.Named
        2#usize)
    ok (cont (iter1, out1, good && b1))

/-- [yedoma::items::take_attempts]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.take_attempts_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  («at» : Std.Usize) (new : Array Std.Usize 2#usize)
  (out : alloc.vec.Vec (Array items.Named 2#usize)) (good : Bool) :
  Result ((alloc.vec.Vec (Array items.Named 2#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => items.take_attempts_loop.body body «at» new
      iter1 out1 good1)
    (iter, out, good)

/-- [yedoma::items::take_attempts]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.take_attempts
  (body : Slice Std.U8) («at» : Std.Usize) (count1 : Std.Usize)
  (new : Array Std.Usize 2#usize) :
  Result ((alloc.vec.Vec (Array items.Named 2#usize)) × Bool)
  := do
  let out := alloc.vec.Vec.with_capacity (Array items.Named 2#usize) count1
  items.take_attempts_loop { start := 0#usize, «end» := count1 } body «at» new
    out true

/-- [yedoma::items::sets]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.sets
  (profile1 : profile.Profile) (preparers : Std.U32) (online : Std.U32) :
  Result Bool
  := do
  let size ←
    if profile1.fixed && (profile1.t < profile1.m)
    then ok profile1.t
    else ok 0#usize
  let i ← core.num.U32.count_ones preparers
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← lift (~~~ preparers)
  let i3 ← lift (online &&& i2)
  let i4 ← core.num.U32.count_ones online
  let i5 ← lift (UScalar.cast .Usize i4)
  ok (((i1 = profile1.m) && (i3 = 0#u32)) && (i5 = size))

/-- [yedoma::items::pair]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.pair
  (profile1 : profile.Profile) (all : Slice items.New) (k : Std.Usize)
  (count1 : Std.Usize) :
  Result Bool
  := do
  let slot ← profile.Profile.bit_slot profile1 k count1
  let i ← 2#usize * k
  let a ← Slice.index_usize all i
  let i1 ← 2#usize * k
  let i2 ← i1 + 1#usize
  let b ← Slice.index_usize all i2
  let c ← profile.Profile.code profile1
  let i3 ← profile.Code.leaders c
  ok ((a.turn = b.turn) && ((i3 > 0#usize) || ((a.slot = slot) && (b.slot =
    slot))))

/-- [yedoma::items::pairs]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.pairs_loop.body
  (profile1 : profile.Profile) (all : Slice items.New) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k =>
    let b ← items.pair profile1 all k count1
    ok (cont (iter1, good && b))

/-- [yedoma::items::pairs]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (profile1 : profile.Profile)
  (all : Slice items.New) (count1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => items.pairs_loop.body profile1 all count1 iter1
      good1)
    (iter, good)

/-- [yedoma::items::pairs]:
    Source: 'yedoma/src/items.rs' -/
@[reducible]
def _root_.yedoma.items.pairs
  (profile1 : profile.Profile) (all : Slice items.New) (count1 : Std.Usize) :
  Result Bool
  := do
  items.pairs_loop { start := 0#usize, «end» := count1 } profile1 all count1
    true

/-- [yedoma::items::nth]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.nth
  (list : Slice items.New) («at» : Std.Usize) : Result (Option items.New) := do
  let i := Slice.len list
  if «at» < i
  then let n ← Slice.index_usize list «at»
       ok (some n)
  else ok none

/-- [yedoma::items::within]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.within_loop.body
  (list : Slice items.New) (turns : Std.Usize) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let n ← Slice.index_usize list i
    let b : Bool ←
      if n.turn < turns
      then do
           let n1 ← Slice.index_usize list i
           ok (n1.slot < slots)
      else ok false
    ok (cont (iter1, good && b))

/-- [yedoma::items::within]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.within_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice items.New)
  (turns : Std.Usize) (slots : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => items.within_loop.body list turns slots iter1 good1)
    (iter, good)

/-- [yedoma::items::within]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.within
  (list : Slice items.New) (turns : Std.Usize) (slots : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len list
  items.within_loop { start := 0#usize, «end» := i } list turns slots true

/-- [yedoma::items::{yedoma::items::Order}::index]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.index
  (self : items.Order) (kind : profile.Kind) (i : Std.Usize) :
  Result Std.Usize
  := do
  match kind with
  | profile.Kind.Low =>
    let i1 := alloc.vec.Vec.len self.kept
    let i2 := alloc.vec.Vec.len self.fresh
    let i3 ← i1 + i2
    i3 + i
  | profile.Kind.Kept => ok i
  | profile.Kind.Fresh => let i1 := alloc.vec.Vec.len self.kept
                          i1 + i

/-- [yedoma::items::{yedoma::items::Order}::gate]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.gate
  (self : items.Order) (i : Std.Usize) : Result Std.Usize := do
  let i1 := alloc.vec.Vec.len self.attempts
  let i2 ← i1 + i
  items.Order.index self profile.Kind.Low i2

/-- [yedoma::items::{yedoma::items::Order}::name]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.name
  (self : items.Order) (batch1 : Array Std.U8 64#usize) (k : Std.Usize)
  (side : Std.Usize) :
  Result items.Name
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      items.Named 2#usize)) self.attempts k
  let named ← Array.index_usize a side
  match named with
  | items.Named.New x =>
    let k1 ← Array.index_usize items.SIDES side
    let i ← items.Order.index self k1 x
    ok { batch := batch1, index := i }
  | items.Named.Carried «name» => ok «name»

/-- [yedoma::items::{yedoma::items::Order}::carried]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.Order.carried_loop.body
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (items.Name × profile.Kind)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (items.Name × profile.Kind))) (alloc.vec.Vec (items.Name × profile.Kind)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v i1
    let i2 ← i % 2#usize
    let named ← Array.index_usize a i2
    match named with
    | items.Named.New _ => ok (cont (iter1, out))
    | items.Named.Carried «name» =>
      let i3 ← i % 2#usize
      let k ← Array.index_usize items.SIDES i3
      let out1 ← alloc.vec.Vec.push out («name», k)
      ok (cont (iter1, out1))

/-- [yedoma::items::{yedoma::items::Order}::carried]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.Order.carried_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (out : alloc.vec.Vec (items.Name × profile.Kind)) :
  Result (alloc.vec.Vec (items.Name × profile.Kind))
  := do
  loop
    (fun (iter1, out1) => items.Order.carried_loop.body v iter1 out1)
    (iter, out)

/-- [yedoma::items::{yedoma::items::Order}::carried]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.carried
  (self : items.Order) :
  Result (alloc.vec.Vec (items.Name × profile.Kind))
  := do
  let i := alloc.vec.Vec.len self.attempts
  let i1 ← 2#usize * i
  items.Order.carried_loop { start := 0#usize, «end» := i1 } self.attempts
    (alloc.vec.Vec.new (items.Name × profile.Kind))

/-- [yedoma::items::{yedoma::items::Order}::batches]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.Order.batches_loop.body
  (carried : alloc.vec.Vec (items.Name × profile.Kind))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref out
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (items.Name ×
        profile.Kind)) carried i
    let i1 ← items.place s n.batch
    let i2 := alloc.vec.Vec.len out
    if i1 = i2
    then
      let (n1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (items.Name
          × profile.Kind)) carried i
      let out1 ← alloc.vec.Vec.push out n1.batch
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::items::{yedoma::items::Order}::batches]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.Order.batches_loop
  (iter : core.ops.range.Range Std.Usize)
  (carried : alloc.vec.Vec (items.Name × profile.Kind))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => items.Order.batches_loop.body carried iter1 out1)
    (iter, out)

/-- [yedoma::items::{yedoma::items::Order}::batches]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.batches
  (self : items.Order) : Result (alloc.vec.Vec (Array Std.U8 64#usize)) := do
  let carried ← items.Order.carried self
  let i := alloc.vec.Vec.len carried
  items.Order.batches_loop { start := 0#usize, «end» := i } carried
    (alloc.vec.Vec.new (Array Std.U8 64#usize))

/-- [yedoma::items::{yedoma::items::Order}::encode]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.Order.encode_loop.body
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v i1
    let i2 ← i % 2#usize
    let n ← Array.index_usize a i2
    let s := alloc.vec.Vec.deref batches
    let a1 ← items.entry n s
    let s1 ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [yedoma::items::{yedoma::items::Order}::encode]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.Order.encode_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.Order.encode_loop.body v batches iter1 out1)
    (iter, out)

/-- [yedoma::items::{yedoma::items::Order}::encode]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.encode
  (self : items.Order) : Result (alloc.vec.Vec Std.U8) := do
  let batches ← items.Order.batches self
  let a ← lift (core.num.U32.to_le_bytes self.online)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := alloc.vec.Vec.len self.kept
  let kept ← lift (UScalar.cast .U8 i)
  let i1 := alloc.vec.Vec.len self.fresh
  let fresh ← lift (UScalar.cast .U8 i1)
  let i2 := alloc.vec.Vec.len self.attempts
  let count1 ← lift (UScalar.cast .U8 i2)
  let i3 ← lift (UScalar.cast .U8 self.gates)
  let i4 := alloc.vec.Vec.len batches
  let i5 ← lift (UScalar.cast .U8 i4)
  let s1 ←
    lift (Array.to_slice (Array.make 5#usize [ kept, fresh, count1, i3, i5 ]))
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 := alloc.vec.Vec.deref batches
  let out2 ← items.put_digests out1 s2
  let s3 := alloc.vec.Vec.deref self.kept
  let out3 ← items.put_new out2 s3
  let s4 := alloc.vec.Vec.deref self.fresh
  let out4 ← items.put_new out3 s4
  let i6 := alloc.vec.Vec.len self.attempts
  let i7 ← 2#usize * i6
  items.Order.encode_loop { start := 0#usize, «end» := i7 } self.attempts
    batches out4

/-- [yedoma::items::{yedoma::items::Order}::twice]: loop body 1:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.Order.twice_loop0_loop0.body
  (v : alloc.vec.Vec (Array items.Named 2#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i1 ← i / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v i1
    let i2 ← i % 2#usize
    let a1 ← Array.index_usize a i2
    let i3 ← k / 2#usize
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v i3
    let i4 ← k % 2#usize
    let b ← Array.index_usize a2 i4
    let b1 ← items.Named.Insts.CoreCmpPartialEqNamed.eq a1 b
    let (iter2, b2) ←
      if b1
      then
        do
        let i5 ← i % 2#usize
        let i6 ← k % 2#usize
        if i5 = i6
        then ok (iter1, true)
        else
          let b3 : Bool ←
            match a1 with
            | items.Named.New _ => ok false
            | items.Named.Carried _ => ok true
          ok (iter1, b3)
      else ok (iter1, false)
    ok (cont (iter2, out || b2))

/-- [yedoma::items::{yedoma::items::Order}::twice]: loop 1:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.Order.twice_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize)) (out : Bool) (i : Std.Usize)
  :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => items.Order.twice_loop0_loop0.body v i iter1 out1)
    (iter, out)

/-- [yedoma::items::{yedoma::items::Order}::twice]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.Order.twice_loop0.body
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      items.Order.twice_loop0_loop0 { start := 0#usize, «end» := i } v out i
    ok (cont (iter1, out1))

/-- [yedoma::items::{yedoma::items::Order}::twice]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.Order.twice_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize)) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => items.Order.twice_loop0.body v iter1 out1)
    (iter, out)

/-- [yedoma::items::{yedoma::items::Order}::twice]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.twice (self : items.Order) : Result Bool := do
  let i := alloc.vec.Vec.len self.attempts
  let i1 ← 2#usize * i
  items.Order.twice_loop0 { start := 0#usize, «end» := i1 } self.attempts false

/-- [yedoma::items::{yedoma::items::Order}::decode]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.decode
  (profile1 : profile.Profile) (preparers : Std.U32) (body : Slice Std.U8) :
  Result (core.result.Result items.Order seed_engine.Abort)
  := do
  let i := Slice.len body
  if i < 9#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize body 4#usize
    let kept ← lift (UScalar.cast .Usize i1)
    let i2 ← Slice.index_usize body 5#usize
    let fresh ← lift (UScalar.cast .Usize i2)
    let i3 ← Slice.index_usize body 6#usize
    let count1 ← lift (UScalar.cast .Usize i3)
    let i4 ← Slice.index_usize body 7#usize
    let gates1 ← lift (UScalar.cast .Usize i4)
    let i5 ← Slice.index_usize body 8#usize
    let listed ← lift (UScalar.cast .Usize i5)
    let i6 ← 64#usize * listed
    let parts ← 9#usize + i6
    let i7 ← 64#usize * listed
    let i8 ← 9#usize + i7
    let i9 ← kept + fresh
    let i10 ← 2#usize * i9
    let named ← i8 + i10
    let i11 ← kept + fresh
    let i12 ← i11 + count1
    let i13 ← i12 + gates1
    let i14 := Slice.len body
    let i15 ← 6#usize * count1
    let i16 ← named + i15
    if ((¬ ((((kept <= profile.MOST) && (fresh <= profile.MOST)) && (count1 <=
      profile.MOST)) && (gates1 <= profile.MOST))) || (i13 = 0#usize)) || (i14
      != i16)
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i17 ← Slice.index_usize body 0#usize
      let i18 ← Slice.index_usize body 1#usize
      let i19 ← Slice.index_usize body 2#usize
      let i20 ← Slice.index_usize body 3#usize
      let online ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i17, i18, i19, i20 ]))
      let (attempts, good) ←
        items.take_attempts body named count1
          (Array.make 2#usize [ kept, fresh ])
      let i21 ← 2#usize * kept
      let i22 ← parts + i21
      let fresh1 ← items.take_new body i22 fresh
      let kept1 ← items.take_new body parts kept
      let b ←
        items.Order.twice
          { online, kept := kept1, fresh := fresh1, attempts, gates := gates1 }
      let v ←
        items.Order.encode
          { online, kept := kept1, fresh := fresh1, attempts, gates := gates1 }
      let b1 ←
        alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne Global
          core.cmp.PartialEqU8 v body
      if ((¬ good) || b) || b1
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let b2 ← items.sets profile1 preparers online
        if b2
        then
          ok (core.result.Result.Ok
            { online, kept := kept1, fresh := fresh1, attempts, gates := gates1
            })
        else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::items::{yedoma::items::Order}::look]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.look
  (self : items.Order) (named : items.Named) (side : Std.Usize)
  (carried : Slice items.New) (next : Std.Usize) :
  Result (Option items.New)
  := do
  match named with
  | items.Named.New x =>
    if side = 0#usize
    then let s := alloc.vec.Vec.deref self.kept
         items.nth s x
    else let s := alloc.vec.Vec.deref self.fresh
         items.nth s x
  | items.Named.Carried _ => items.nth carried next

/-- [yedoma::items::{yedoma::items::Order}::known]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.Order.known_loop.body
  (i : Std.U32) (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (carried : Slice items.New) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec items.New) (good : Bool) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.New) × Bool × Std.Usize) ((alloc.vec.Vec items.New) × Bool ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good, next))
  | some i2 =>
    let i3 ← i2 / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v2 i3
    let i4 ← i2 % 2#usize
    let named ← Array.index_usize a i4
    let i5 ← i2 % 2#usize
    let found ←
      items.Order.look
        { online := i, kept := v, fresh := v1, attempts := v2, gates := i1 }
        named i5 carried next
    let b := core.option.Option.is_some found
    let b1 : Bool ←
      match named with
      | items.Named.New _ => ok false
      | items.Named.Carried _ => ok true
    let i6 ← lift (UScalar.cast_fromBool .Usize b1)
    let next1 ← next + i6
    let n ←
      lift (core.option.Option.unwrap_or found
        ({ turn := 0#usize, slot := 0#usize } : items.New))
    let out1 ← alloc.vec.Vec.push out n
    ok (cont (iter1, out1, good && b, next1))

/-- [yedoma::items::{yedoma::items::Order}::known]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.Order.known_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (carried : Slice items.New) (out : alloc.vec.Vec items.New) (good : Bool)
  (next : Std.Usize) :
  Result ((alloc.vec.Vec items.New) × Bool × Std.Usize)
  := do
  loop
    (fun (iter1, out1, good1, next1) => items.Order.known_loop.body i v v1 v2
      i1 carried iter1 out1 good1 next1)
    (iter, out, good, next)

/-- [yedoma::items::{yedoma::items::Order}::known]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.known
  (self : items.Order) (carried : Slice items.New) :
  Result ((alloc.vec.Vec items.New) × Bool)
  := do
  let i := alloc.vec.Vec.len self.attempts
  let i1 ← 2#usize * i
  let (out, good, next) ←
    items.Order.known_loop { start := 0#usize, «end» := i1 } self.online
      self.kept self.fresh self.attempts self.gates carried (alloc.vec.Vec.new
      items.New) true 0#usize
  if good
  then let i2 := Slice.len carried
       ok (out, decide (next = i2))
  else ok (out, false)

/-- [yedoma::items::{yedoma::items::Order}::fits]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.fits
  (self : items.Order) (profile1 : profile.Profile) (carried : Slice items.New)
  :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let c ← profile.Profile.code profile1
  let i ← profile.Code.leaders c
  let (turns, slots) ←
    if i > 0#usize
    then ok (profile1.m, 1#usize)
    else ok (1#usize, profile1.slots)
  let (all, found) ← items.Order.known self carried
  let s := alloc.vec.Vec.deref self.kept
  let b ← items.within s turns slots
  let s1 := alloc.vec.Vec.deref self.fresh
  let b1 ← items.within s1 turns slots
  let s2 := alloc.vec.Vec.deref all
  let i1 := alloc.vec.Vec.len self.attempts
  let b2 ← items.pairs profile1 s2 i1
  if (found && (b && b1)) && b2
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::items::{yedoma::items::Order}::held]: loop body 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop_body]
def _root_.yedoma.items.Order.held_loop.body
  (carried : Slice (items.Origin × items.New))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (o1, _) ← Slice.index_usize carried i
    let s ← lift (Array.to_slice o1.rid)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let (_, n) ← Slice.index_usize carried i
    let i1 ← lift (UScalar.cast .U8 n.turn)
    let (_, n1) ← Slice.index_usize carried i
    let i2 ← lift (UScalar.cast .U8 n1.slot)
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ i1, i2 ]))
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [yedoma::items::{yedoma::items::Order}::held]: loop 0:
    Source: 'yedoma/src/items.rs' -/
@[rust_loop]
def _root_.yedoma.items.Order.held_loop
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (items.Origin × items.New)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.Order.held_loop.body carried iter1 out1)
    (iter, out)

/-- [yedoma::items::{yedoma::items::Order}::held]:
    Source: 'yedoma/src/items.rs' -/
def _root_.yedoma.items.Order.held
  (self : items.Order) (carried : Slice (items.Origin × items.New)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len carried
  let i1 ← 66#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len carried
  items.Order.held_loop { start := 0#usize, «end» := i2 } carried out

end yedoma
