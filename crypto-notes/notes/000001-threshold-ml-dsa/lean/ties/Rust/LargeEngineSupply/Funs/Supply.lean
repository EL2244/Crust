-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineSupply.Types
import Rust.LargeEngineSupply.Funs.AllocSrcVecMod
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::supply::parity]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.parity_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («from» : Slice Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← baseBaseInst.get «from» i
    let to1 ← base.Bit.Insts.Large_engineBaseBaseU64.put «to» i i1
    ok (cont (iter1, to1))

/-- [large_engine::supply::parity]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.parity_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («from» : Slice Clause0_Word)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => supply.parity_loop0_loop0.body baseBaseInst «from»
      iter1 to1)
    (iter, «to»)

/-- [large_engine::supply::parity]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.parity_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes base.Bit Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes base.Bit
    Std.U64)) (base.Planes base.Bit Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let «from» ←
      base.Planes.plane baseBaseInst { planes := i, count := i1, data := v } c
    let («to», plane_mut_back) ←
      base.Planes.plane_mut base.Bit.Insts.Large_engineBaseBaseU64 out c
    let to1 ←
      supply.parity_loop0_loop0 baseBaseInst { start := 0#usize, «end» := i1 }
        «from» «to»
    let out1 := plane_mut_back to1
    ok (cont (iter1, out1))

/-- [large_engine::supply::parity]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.parity_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (out : base.Planes base.Bit Std.U64) :
  Result (base.Planes base.Bit Std.U64)
  := do
  loop
    (fun (iter1, out1) => supply.parity_loop0.body baseBaseInst i i1 v iter1
      out1)
    (iter, out)

/-- [large_engine::supply::parity]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.parity
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : base.Planes B Clause0_Word) :
  Result (base.Planes base.Bit Std.U64)
  := do
  let out ←
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 x.planes x.count
  supply.parity_loop0 baseBaseInst { start := 0#usize, «end» := x.planes }
    x.planes x.count x.data out

/-- [large_engine::supply::{impl core::clone::Clone for large_engine::supply::Kind}::clone]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Kind.Insts.CoreCloneClone.clone
  (self : supply.Kind) : Result supply.Kind := do
  ok self

/-- Trait implementation: [large_engine::supply::{impl core::clone::Clone for large_engine::supply::Kind}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Kind.Insts.CoreCloneClone : core.clone.Clone supply.Kind := {
  clone := supply.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::supply::{impl core::marker::Copy for large_engine::supply::Kind}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Kind.Insts.CoreMarkerCopy : core.marker.Copy supply.Kind := {
  cloneInst := supply.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::supply::{impl core::marker::StructuralPartialEq for large_engine::supply::Kind}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq supply.Kind := {
}

/-- [large_engine::supply::{impl core::cmp::PartialEq<large_engine::supply::Kind> for large_engine::supply::Kind}::eq]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : supply.Kind) (other : supply.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | supply.Kind.Wire __self_0 =>
      match other with
      | supply.Kind.Wire __arg1_0 =>
        program.Shape.Insts.CoreCmpPartialEqShape.eq __self_0 __arg1_0
      | supply.Kind.Aimed _ => ok true
      | supply.Kind.Zero _ => ok true
      | supply.Kind.Gate => ok true
    | supply.Kind.Aimed __self_0 =>
      match other with
      | supply.Kind.Wire _ => ok true
      | supply.Kind.Aimed __arg1_0 =>
        program.Shape.Insts.CoreCmpPartialEqShape.eq __self_0 __arg1_0
      | supply.Kind.Zero _ => ok true
      | supply.Kind.Gate => ok true
    | supply.Kind.Zero __self_0 =>
      match other with
      | supply.Kind.Wire _ => ok true
      | supply.Kind.Aimed _ => ok true
      | supply.Kind.Zero __arg1_0 =>
        core.cmp.impls.PartialEqBool.eq __self_0 __arg1_0
      | supply.Kind.Gate => ok true
    | supply.Kind.Gate => ok true
  else ok false

/-- Trait implementation: [large_engine::supply::{impl core::cmp::PartialEq<large_engine::supply::Kind> for large_engine::supply::Kind}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
impl_def supply.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq
  supply.Kind supply.Kind := {
  eq := supply.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    supply.Kind.Insts.CoreCmpPartialEqKind
}

/-- [large_engine::supply::{impl core::cmp::Eq for large_engine::supply::Kind}::assert_fields_are_eq]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : supply.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::supply::{impl core::cmp::Eq for large_engine::supply::Kind}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Kind.Insts.CoreCmpEq : core.cmp.Eq supply.Kind := {
  partialEqInst := supply.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := supply.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::supply::{impl core::clone::Clone for large_engine::supply::Frame}::clone]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.Insts.CoreCloneClone.clone
  (self : supply.Frame) : Result supply.Frame := do
  let k ← supply.Kind.Insts.CoreCloneClone.clone self.kind
  let i ← lift (core.clone.impls.CloneUsize.clone self.start)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.free)
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × Std.Usize)) self.extra
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.left
  ok { kind := k, start := i, free := i1, extra := v, left := v1 }

/-- Trait implementation: [large_engine::supply::{impl core::clone::Clone for large_engine::supply::Frame}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Frame.Insts.CoreCloneClone : core.clone.Clone supply.Frame := {
  clone := supply.Frame.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::supply::{impl core::marker::StructuralPartialEq for large_engine::supply::Frame}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Frame.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq supply.Frame := {
}

/-- [large_engine::supply::{impl core::cmp::PartialEq<large_engine::supply::Frame> for large_engine::supply::Frame}::eq]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.Insts.CoreCmpPartialEqFrame.eq
  (self : supply.Frame) (other : supply.Frame) : Result Bool := do
  let b ← supply.Kind.Insts.CoreCmpPartialEqKind.eq self.kind other.kind
  if b
  then
    if self.start = other.start
    then
      if self.free = other.free
      then
        let b1 ←
          alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
            core.cmp.PartialEqUsize core.cmp.PartialEqUsize) self.extra
            other.extra
        if b1
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.left
            other.left
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::supply::{impl core::cmp::PartialEq<large_engine::supply::Frame> for large_engine::supply::Frame}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
impl_def supply.Frame.Insts.CoreCmpPartialEqFrame : core.cmp.PartialEq
  supply.Frame supply.Frame := {
  eq := supply.Frame.Insts.CoreCmpPartialEqFrame.eq
  ne := core.cmp.PartialEq.ne.trait_default
    supply.Frame.Insts.CoreCmpPartialEqFrame
}

/-- [large_engine::supply::{impl core::cmp::Eq for large_engine::supply::Frame}::assert_fields_are_eq]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.Insts.CoreCmpEq.assert_fields_are_eq
  (self : supply.Frame) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::supply::{impl core::cmp::Eq for large_engine::supply::Frame}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Frame.Insts.CoreCmpEq : core.cmp.Eq supply.Frame := {
  partialEqInst := supply.Frame.Insts.CoreCmpPartialEqFrame
  assert_fields_are_eq := supply.Frame.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::supply::{large_engine::supply::Logs}::new]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Logs.new_loop.body
  (e : seed_engine.small.Small) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.Usize 256#usize) (a1 : Array Std.U8 255#usize) (x : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    256#usize) × (Array Std.U8 255#usize) × Std.U8) ((Array Std.Usize
    256#usize) × (Array Std.U8 255#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some i =>
    let a2 ← Array.update a1 i x
    let i1 ← lift (UScalar.cast .Usize x)
    let a3 ← Array.update a i1 i
    let i2 ← seed_engine.small.Small.double e x
    let x1 ← lift (x ^^^ i2)
    ok (cont (iter1, a3, a2, x1))

/-- [large_engine::supply::{large_engine::supply::Logs}::new]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Logs.new_loop
  (iter : core.ops.range.Range Std.Usize) (e : seed_engine.small.Small)
  (a : Array Std.Usize 256#usize) (a1 : Array Std.U8 255#usize) (x : Std.U8) :
  Result ((Array Std.Usize 256#usize) × (Array Std.U8 255#usize))
  := do
  loop
    (fun (iter1, a2, a3, x1) => supply.Logs.new_loop.body e iter1 a2 a3 x1)
    (iter, a, a1, x)

/-- [large_engine::supply::{large_engine::supply::Logs}::new]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Logs.new : Result supply.Logs := do
  let e ← seed_engine.small.Small.of 16#usize
  let a := Array.repeat 256#usize 0#usize
  let a1 := Array.repeat 255#usize 0#u8
  let (a2, a3) ←
    supply.Logs.new_loop { start := 0#usize, «end» := 255#usize } e a a1 1#u8
  ok { log := a2, exp := a3 }

/-- [large_engine::supply::{large_engine::supply::Logs}::mul]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Logs.mul
  (self : supply.Logs) (a : Std.U8) (b : Std.U8) : Result Std.U8 := do
  if a = 0#u8
  then ok 0#u8
  else
    if b = 0#u8
    then ok 0#u8
    else
      let i ← lift (UScalar.cast .Usize a)
      let i1 ← Array.index_usize self.log i
      let i2 ← lift (UScalar.cast .Usize b)
      let i3 ← Array.index_usize self.log i2
      let i4 ← i1 + i3
      let i5 ← i4 % 255#usize
      Array.index_usize self.exp i5

/-- [large_engine::supply::{large_engine::supply::Logs}::product]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Logs.product_loop.body
  (self : supply.Logs) (nodes : Slice Std.U8) (x : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize nodes i
    let i2 ← lift (i1 ^^^ x)
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← Array.index_usize self.log i3
    let out1 ← out + i4
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Logs}::product]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Logs.product_loop
  (iter : core.ops.range.Range Std.Usize) (self : supply.Logs)
  (nodes : Slice Std.U8) (x : Std.U8) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => supply.Logs.product_loop.body self nodes x iter1
      out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Logs}::product]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Logs.product
  (self : supply.Logs) (nodes : Slice Std.U8) (x : Std.U8) :
  Result Std.Usize
  := do
  let i := Slice.len nodes
  let out ←
    supply.Logs.product_loop { start := 0#usize, «end» := i } self nodes x
      0#usize
  out % 255#usize

/-- [large_engine::supply::byte]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.byte_loop.body
  (a : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← lift (i &&& 1#u64)
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← i2 <<< c
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [large_engine::supply::byte]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.byte_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => supply.byte_loop.body a iter1 out1)
    (iter, out)

/-- [large_engine::supply::byte]:
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.byte (a : Array Std.U64 8#usize) : Result Std.U8 := do
  supply.byte_loop { start := 0#usize, «end» := 8#usize } a 0#u8

/-- [large_engine::supply::{large_engine::supply::Logs}::value]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Logs.value_loop.body
  (self : supply.Logs) (below : Slice Std.Usize)
  (unknown : Slice (Std.Usize × (Array Std.U64 8#usize))) (x : Std.U8)
  (above : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (s, _) ← Slice.index_usize unknown k
    let i ← above + 510#usize
    let i1 ← lift (UScalar.cast .U8 s)
    let i2 ← lift (x ^^^ i1)
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← Array.index_usize self.log i3
    let i5 ← i - i4
    let i6 ← Slice.index_usize below s
    let i7 ← i5 - i6
    let i8 ← i7 % 255#usize
    let weight ← Array.index_usize self.exp i8
    let (_, a) ← Slice.index_usize unknown k
    let i9 ← supply.byte a
    let i10 ← supply.Logs.mul self weight i9
    let out1 ← lift (out ^^^ i10)
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Logs}::value]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Logs.value_loop
  (iter : core.ops.range.Range Std.Usize) (self : supply.Logs)
  (below : Slice Std.Usize)
  (unknown : Slice (Std.Usize × (Array Std.U64 8#usize))) (x : Std.U8)
  (above : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => supply.Logs.value_loop.body self below unknown x
      above iter1 out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Logs}::value]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Logs.value
  (self : supply.Logs) (below : Slice Std.Usize)
  (unknown : Slice (Std.Usize × (Array Std.U64 8#usize))) (x : Std.U8)
  (above : Std.Usize) :
  Result Std.U8
  := do
  let i := Slice.len unknown
  supply.Logs.value_loop { start := 0#usize, «end» := i } self below unknown x
    above 0#u8

/-- [large_engine::supply::{large_engine::supply::Logs}::rows]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Logs.rows_loop0_loop0.body
  (u : Std.Usize) (value : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← lift (UScalar.cast .U64 value)
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← u % 64#usize
    let i4 ← i2 <<< i3
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) out c
    let i5 ← u / 64#usize
    let (i6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i5
    let i7 ← lift (i6 ||| i4)
    let v1 := index_mut_back1 i7
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Logs}::rows]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Logs.rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (u : Std.Usize)
  (value : Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => supply.Logs.rows_loop0_loop0.body u value iter1 out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Logs}::rows]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Logs.rows_loop0.body
  (self : supply.Logs)
  (unknowns : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (x : Std.U8) (below : Slice Std.Usize) (cover : Bool) (above : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let v ← Slice.index_usize unknowns u
    let s := alloc.vec.Vec.deref v
    let value ← supply.Logs.value self below s x above
    let value1 ← if cover
                 then 1#u8 <<< u
                 else ok value
    let out1 ←
      supply.Logs.rows_loop0_loop0 { start := 0#usize, «end» := 8#usize } out u
        value1
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Logs}::rows]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Logs.rows_loop0
  (iter : core.ops.range.Range Std.Usize) (self : supply.Logs)
  (unknowns : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (x : Std.U8) (below : Slice Std.Usize) (cover : Bool) (above : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => supply.Logs.rows_loop0.body self unknowns x below
      cover above iter1 out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Logs}::rows]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Logs.rows
  (self : supply.Logs) (p : ((Slice Std.U8) × (Slice Std.Usize)))
  (unknowns : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (p1 : (Std.U8 × Bool)) (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let (nodes, below) := p
  let (x, cover) := p1
  let above ← supply.Logs.product self nodes x
  let i := Slice.len unknowns
  let i1 ← core.num.Usize.div_ceil i 64#usize
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      8#usize
  supply.Logs.rows_loop0 { start := 0#usize, «end» := count } self unknowns x
    below cover above out

/-- [large_engine::supply::unit]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.unit (c : Std.Usize) : Result (Array Std.U64 8#usize) := do
  let out := Array.repeat 8#usize 0#u64
  Array.update out c 1#u64

/-- [large_engine::supply::aim]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.aim_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) (row : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (value : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some c =>
    let i ← Array.index_usize row c
    let i1 ← Array.index_usize a c
    let i2 ← baseBaseInst.mul i i1
    let value1 ← baseBaseInst.add value i2
    ok (cont (iter1, value1))

/-- [large_engine::supply::aim]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.aim_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (row : Array Std.U64 8#usize) (value : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, value1) => supply.aim_loop0_loop0.body baseBaseInst a row
      iter1 value1)
    (iter, value)

/-- [large_engine::supply::aim]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.aim_loop0_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (image : Array Std.U64 8#usize) (value : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize out c
    let i1 ← Array.index_usize image c
    let i2 ← baseBaseInst.mul value i1
    let i3 ← baseBaseInst.add i i2
    let a ← Array.update out c i3
    ok (cont (iter1, a))

/-- [large_engine::supply::aim]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.aim_loop0_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize)
  (image : Array Std.U64 8#usize) (value : Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => supply.aim_loop0_loop1.body baseBaseInst image value
      iter1 out1)
    (iter, out)

/-- [large_engine::supply::aim]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.aim_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let row ← points.lane_out baseBaseInst b
    let image ← points.lane_in baseBaseInst b
    let r ← baseBaseInst.RING
    let i ← base.Ring.planes r
    let value ←
      supply.aim_loop0_loop0 baseBaseInst { start := 0#usize, «end» := i } a
        row 0#u64
    let r1 ← baseBaseInst.RING
    let i1 ← base.Ring.planes r1
    let out1 ←
      supply.aim_loop0_loop1 baseBaseInst { start := 0#usize, «end» := i1 } out
        image value
    ok (cont (iter1, out1))

/-- [large_engine::supply::aim]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.aim_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => supply.aim_loop0.body baseBaseInst a iter1 out1)
    (iter, out)

/-- [large_engine::supply::aim]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.aim
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let r ← baseBaseInst.RING
  let i ← base.Ring.lanes r
  supply.aim_loop0 baseBaseInst { start := 0#usize, «end» := i } a out

/-- [large_engine::supply::images]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.images_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ← points.lane_in baseBaseInst b
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [large_engine::supply::images]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.images_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => supply.images_loop.body baseBaseInst iter1 out1)
    (iter, out)

/-- [large_engine::supply::images]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.images
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let r ← baseBaseInst.RING
  let i ← base.Ring.lanes r
  supply.images_loop baseBaseInst { start := 0#usize, «end» := i }
    (alloc.vec.Vec.new (Array Std.U64 8#usize))

/-- [large_engine::supply::units]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.units_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ← supply.unit c
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [large_engine::supply::units]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.units_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => supply.units_loop.body iter1 out1)
    (iter, out)

/-- [large_engine::supply::units]:
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.units
  (w : Std.Usize) : Result (alloc.vec.Vec (Array Std.U64 8#usize)) := do
  supply.units_loop { start := 0#usize, «end» := w } (alloc.vec.Vec.new (Array
    Std.U64 8#usize))

/-- [large_engine::supply::KERNEL]
    Source: 'large-engine/src/supply.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.supply.KERNEL : Array Std.Usize 4#usize :=
  Array.make 4#usize [ 1#usize, 2#usize, 4#usize, 5#usize ]

/-- [large_engine::supply::basis]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.basis_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (t : Array Std.U64 15#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let x ← supply.unit c
    let i ← Array.index_usize t c
    let i1 ← Array.index_usize t 5#usize
    let i2 ← baseBaseInst.inverse i1
    let i3 ← baseBaseInst.mul i i2
    let i4 ← baseBaseInst.neg i3
    let (_, index_mut_back) ← Array.index_mut_usize x 5#usize
    if c != 5#usize
    then
      let x1 := index_mut_back i4
      let out1 ← alloc.vec.Vec.push out x1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::supply::basis]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.basis_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) (t : Array Std.U64 15#usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => supply.basis_loop0.body baseBaseInst t iter1 out1)
    (iter, out)

/-- [large_engine::supply::basis]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.basis_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize supply.KERNEL c
    let a ← supply.unit i
    let i1 ← Array.index_usize supply.KERNEL c
    let a1 ← supply.unit i1
    let a2 ← supply.aim baseBaseInst a1
    let a3 ← points.sub baseBaseInst a a2
    let out1 ← alloc.vec.Vec.push out a3
    ok (cont (iter1, out1))

/-- [large_engine::supply::basis]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.basis_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => supply.basis_loop1.body baseBaseInst iter1 out1)
    (iter, out)

/-- [large_engine::supply::basis]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.basis
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (kind : supply.Kind) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  match kind with
  | supply.Kind.Wire s =>
    match s with
    | program.Shape.Lanes => supply.images baseBaseInst
    | program.Shape.Whole => supply.units w
    | program.Shape.Equal =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.Plain =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.Level =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.Low _ =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.OneLanes => supply.images baseBaseInst
    | program.Shape.OneWhole => supply.units w
    | program.Shape.OnePlain =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.OneTrace =>
      let t ← points.traces baseBaseInst
      supply.basis_loop0 baseBaseInst { start := 0#usize, «end» := w }
        (alloc.vec.Vec.new (Array Std.U64 8#usize)) t
  | supply.Kind.Aimed s =>
    match s with
    | program.Shape.Lanes => supply.images baseBaseInst
    | program.Shape.Whole =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.Equal =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.Plain =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.Level =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.Low _ =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.OneLanes => supply.images baseBaseInst
    | program.Shape.OneWhole =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.OnePlain =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
    | program.Shape.OneTrace =>
      let a ← supply.unit 0#usize
      alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 8#usize)) a
  | supply.Kind.Zero b =>
    if b
    then ok (alloc.vec.Vec.new (Array Std.U64 8#usize))
    else
      let i ←
        if w = 1#usize
        then ok 0#usize
        else do
             let s ← lift (Array.to_slice supply.KERNEL)
             ok (Slice.len s)
      supply.basis_loop1 baseBaseInst { start := 0#usize, «end» := i }
        (alloc.vec.Vec.new (Array Std.U64 8#usize))
  | supply.Kind.Gate => ok (alloc.vec.Vec.new (Array Std.U64 8#usize))

/-- [large_engine::supply::{large_engine::supply::Kind}::slots]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Kind.slots
  (self : supply.Kind) (terms : points.Terms) : Result Std.Usize := do
  match self with
  | supply.Kind.Wire shape =>
    let b ← program.Shape.single shape
    if b
    then ok 1#usize
    else ok terms.slots
  | supply.Kind.Aimed shape =>
    let b ← program.Shape.single shape
    if b
    then ok 1#usize
    else ok terms.slots
  | supply.Kind.Zero _ => ok terms.slots
  | supply.Kind.Gate => ok terms.slots

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Kind.unknowns_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Kind) (last : Slice (Array Std.U64 8#usize)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (Array Std.U64 8#usize)))) (alloc.vec.Vec (Std.Usize × (Array
    Std.U64 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some s =>
    let gate ← supply.Kind.Insts.CoreCmpPartialEqKind.eq self supply.Kind.Gate
    if gate
    then
      let a ← Slice.index_usize last s
      let a1 ← supply.unit c
      let a2 ← points.mul baseBaseInst a a1
      let a3 ← supply.aim baseBaseInst a2
      let all1 ← alloc.vec.Vec.push all (s, a3)
      ok (cont (iter1, all1))
    else
      let a ← supply.unit c
      let all1 ← alloc.vec.Vec.push all (s, a)
      ok (cont (iter1, all1))

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Kind.unknowns_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Kind)
  (last : Slice (Array Std.U64 8#usize)) (c : Std.Usize)
  (all : alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))) :
  Result (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))
  := do
  loop
    (fun (iter1, all1) => supply.Kind.unknowns_loop0_loop0.body baseBaseInst
      self last c iter1 all1)
    (iter, all)

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Kind.unknowns_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Kind) (last : Slice (Array Std.U64 8#usize))
  (slots : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let all :=
      alloc.vec.Vec.with_capacity (Std.Usize × (Array Std.U64 8#usize)) slots
    let all1 ←
      supply.Kind.unknowns_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := slots } self last c all
    let out1 ← alloc.vec.Vec.push out all1
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Kind.unknowns_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Kind)
  (last : Slice (Array Std.U64 8#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (slots : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  := do
  loop
    (fun (iter1, out1) => supply.Kind.unknowns_loop0.body baseBaseInst self
      last slots iter1 out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop body 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Kind.unknowns_loop1_loop0.body
  (each : alloc.vec.Vec (Array Std.U64 8#usize)) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) each i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (s, a) ] : Array
        (Std.Usize × (Array Std.U64 8#usize)) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let out1 ← alloc.vec.Vec.push out ret
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Kind.unknowns_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec (Array Std.U64 8#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (s : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  := do
  loop
    (fun (iter1, out1) => supply.Kind.unknowns_loop1_loop0.body each s iter1
      out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Kind.unknowns_loop1.body
  (each : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i := alloc.vec.Vec.len each
    let out1 ←
      supply.Kind.unknowns_loop1_loop0 { start := 0#usize, «end» := i } each
        out s
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Kind.unknowns_loop1
  (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec (Array Std.U64 8#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  := do
  loop
    (fun (iter1, out1) => supply.Kind.unknowns_loop1.body each iter1 out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Kind}::unknowns]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Kind.unknowns
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Kind) (terms : points.Terms)
  (last : Slice (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  := do
  let each ← supply.basis baseBaseInst self
  let (self1, slots) ←
    match self with
    | supply.Kind.Wire s =>
      do
      let i ←
        match s with
        | program.Shape.Lanes => supply.Kind.slots self terms
        | program.Shape.Whole => supply.Kind.slots self terms
        | program.Shape.Equal => supply.Kind.slots self terms
        | program.Shape.Plain => supply.Kind.slots self terms
        | program.Shape.Level => supply.Kind.slots self terms
        | program.Shape.Low k => ok k
        | program.Shape.OneLanes => supply.Kind.slots self terms
        | program.Shape.OneWhole => supply.Kind.slots self terms
        | program.Shape.OnePlain => supply.Kind.slots self terms
        | program.Shape.OneTrace => supply.Kind.slots self terms
      ok (self, i)
    | supply.Kind.Aimed _ =>
      do
      let slots1 ← supply.Kind.slots self terms
      ok (self, slots1)
    | supply.Kind.Zero _ =>
      do
      let slots1 ← supply.Kind.slots self terms
      ok (self, slots1)
    | supply.Kind.Gate =>
      do
      let slots1 ← supply.Kind.slots supply.Kind.Gate terms
      ok (supply.Kind.Gate, slots1)
  let (self2, b) ←
    match self1 with
    | supply.Kind.Wire s =>
      do
      let b1 : Bool ←
        match s with
        | program.Shape.Lanes => ok false
        | program.Shape.Whole => ok false
        | program.Shape.Equal => ok true
        | program.Shape.Plain => ok false
        | program.Shape.Level => ok true
        | program.Shape.Low _ => ok false
        | program.Shape.OneLanes => ok false
        | program.Shape.OneWhole => ok false
        | program.Shape.OnePlain => ok false
        | program.Shape.OneTrace => ok false
      ok (self1, b1)
    | supply.Kind.Aimed _ => ok (self1, false)
    | supply.Kind.Zero _ => ok (self1, false)
    | supply.Kind.Gate => ok (supply.Kind.Gate, true)
  if b
  then
    let b1 ←
      supply.Kind.Insts.CoreCmpPartialEqKind.eq self2 (supply.Kind.Wire
        program.Shape.Equal)
    let i ←
      if b1
      then ok 1#usize
      else do
           let r ← baseBaseInst.RING
           base.Ring.planes r
    supply.Kind.unknowns_loop0 baseBaseInst { start := 0#usize, «end» := i }
      self2 last (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × (Array Std.U64
      8#usize)))) slots
  else
    let b1 : Bool ←
      match self2 with
      | supply.Kind.Wire _ => ok false
      | supply.Kind.Aimed _ => ok true
      | supply.Kind.Zero _ => ok false
      | supply.Kind.Gate => ok false
    if b1
    then
      ok (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × (Array Std.U64
        8#usize))))
    else
      supply.Kind.unknowns_loop1 { start := 0#usize, «end» := slots } each
        (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × (Array Std.U64
        8#usize))))

/-- [large_engine::supply::weights]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.weights_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some l =>
    if l != j
    then
      let a1 ←
        points.Terms.point baseBaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } j
      let a2 ←
        points.Terms.point baseBaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } l
      let a3 ← points.sub baseBaseInst a1 a2
      let below1 ← points.mul baseBaseInst below a3
      ok (cont (iter1, below1))
    else ok (cont (iter1, below))

/-- [large_engine::supply::weights]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.weights_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (j : Std.Usize) (below : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, below1) => supply.weights_loop0.body baseBaseInst i i1 i2 i3 a
      j iter1 below1)
    (iter, below)

/-- [large_engine::supply::weights]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.weights_loop1_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (j : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done above)
  | some l =>
    if l != j
    then
      let a1 ←
        points.Terms.slot baseBaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } s
      let a2 ←
        points.Terms.point baseBaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } l
      let a3 ← points.sub baseBaseInst a1 a2
      let above1 ← points.mul baseBaseInst above a3
      ok (cont (iter1, above1))
    else ok (cont (iter1, above))

/-- [large_engine::supply::weights]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.weights_loop1_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (j : Std.Usize) (s : Std.Usize) (above : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, above1) => supply.weights_loop1_loop0.body baseBaseInst i i1
      i2 i3 a j s iter1 above1)
    (iter, above)

/-- [large_engine::supply::weights]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.weights_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (j : Std.Usize) (below : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let above ←
      supply.weights_loop1_loop0 baseBaseInst { start := 0#usize, «end» := i }
        i i1 i2 i3 a j s below
    let out1 ← alloc.vec.Vec.push out above
    ok (cont (iter1, out1))

/-- [large_engine::supply::weights]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.weights_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (j : Std.Usize) (below : Array Std.U64 8#usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => supply.weights_loop1.body baseBaseInst i i1 i2 i3 a j
      below iter1 out1)
    (iter, out)

/-- [large_engine::supply::weights]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.weights
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (j : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let below ← points.constant 1#u64
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) terms.slots
  let below1 ←
    supply.weights_loop0 baseBaseInst { start := 0#usize, «end» := terms.n }
      terms.n terms.f terms.slots terms.base terms.numbers j below
  let below2 ← points.inverse baseBaseInst below1
  supply.weights_loop1 baseBaseInst { start := 0#usize, «end» := terms.slots }
    terms.n terms.f terms.slots terms.base terms.numbers j below2 out

/-- [large_engine::supply::reader]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.reader_loop0_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (w : Std.Usize) (lanes : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : Std.Usize) (row : Array Std.U64 8#usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some k =>
    let i1 ← v1 * i
    let «at» ← i1 + k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2
        «at»
    let i3 ← Array.index_usize row c
    let i4 ← v1 / lanes
    let i5 ← i4 * w
    let i6 ← i5 + c
    let i7 ← i6 * i
    let i8 ← i7 + k
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i8
    let i10 ← baseBaseInst.mul i3 i9
    let i11 ← baseBaseInst.add i2 i10
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v2 «at»
    let v3 := index_mut_back i11
    ok (cont (iter1, v3))

/-- [large_engine::supply::reader]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.reader_loop0_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize) (lanes : Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (v2 : Std.Usize) (row : Array Std.U64 8#usize) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v3) => supply.reader_loop0_loop0_loop0.body baseBaseInst w
      lanes i v v2 row c iter1 v3)
    (iter, v1)

/-- [large_engine::supply::reader]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.reader_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (w : Std.Usize) (lanes : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : Std.Usize) (row : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some c =>
    let v3 ←
      supply.reader_loop0_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := i } w lanes i v v2 v1 row c
    ok (cont (iter1, v3))

/-- [large_engine::supply::reader]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.reader_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize) (lanes : Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (v2 : Std.Usize) (row : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v3) => supply.reader_loop0_loop0.body baseBaseInst w lanes i v
      v2 row iter1 v3)
    (iter, v1)

/-- [large_engine::supply::reader]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.reader_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (w : Std.Usize) (lanes : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some v2 =>
    let i1 ← v2 % lanes
    let row ← points.lane_out baseBaseInst i1
    let v3 ←
      supply.reader_loop0_loop0 baseBaseInst { start := 0#usize, «end» := w } w
        lanes i v v1 v2 row
    ok (cont (iter1, v3))

/-- [large_engine::supply::reader]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.reader_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize) (lanes : Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v2) => supply.reader_loop0.body baseBaseInst w lanes i v iter1
      v2)
    (iter, v1)

/-- [large_engine::supply::reader]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.reader
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (weights : Slice (Array Std.U64 8#usize)) :
  Result base.Matrix
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let r1 ← baseBaseInst.RING
  let lanes ← base.Ring.lanes r1
  let i := Slice.len weights
  let i1 ← i / terms.slots
  let all ← points.expand baseBaseInst weights i1
  let i2 ← terms.slots * lanes
  let out ← base.Matrix.new i2 all.cols
  let v ←
    supply.reader_loop0 baseBaseInst { start := 0#usize, «end» := out.rows } w
      lanes all.cols all.at out.at
  ok { out with «at» := v }

/-- [large_engine::supply::independent]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.independent_loop0_loop0.body
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64))) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k =>
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U64))) base1 i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v k
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        row k
    let i3 ← lift (i2 ^^^ i1)
    let row1 := index_mut_back i3
    ok (cont (iter1, row1))

/-- [large_engine::supply::independent]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.independent_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64)))
  (row : alloc.vec.Vec Std.U64) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, row1) => supply.independent_loop0_loop0.body base1 i iter1
      row1)
    (iter, row)

/-- [large_engine::supply::independent]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.independent_loop0.body
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64)))
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U64))) base1 i
    let i2 ← i1 / 64#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) row
        i2
    let (i4, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U64))) base1 i
    let i5 ← i4 % 64#usize
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 1#u64)
    if i7 = 1#u64
    then
      let i8 := alloc.vec.Vec.len row
      let row1 ←
        supply.independent_loop0_loop0 { start := 0#usize, «end» := i8 } base1
          row i
      ok (cont (iter1, row1))
    else ok (cont (iter1, row))

/-- [large_engine::supply::independent]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.independent_loop0
  (iter : core.ops.range.Range Std.Usize)
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64)))
  (row : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, row1) => supply.independent_loop0.body base1 iter1 row1)
    (iter, row)

/-- [large_engine::supply::independent]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.independent_loop1.body
  (row : alloc.vec.Vec Std.U64) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len row
  if k < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) row k
    if i1 = 0#u64
    then let k1 ← k + 1#usize
         ok (cont k1)
    else ok (done k)
  else ok (done k)

/-- [large_engine::supply::independent]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.independent_loop1
  (row : alloc.vec.Vec Std.U64) (k : Std.Usize) : Result Std.Usize := do
  loop
    (fun k1 => supply.independent_loop1.body row k1)
    k

/-- [large_engine::supply::independent]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.independent
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64)))
  (row : alloc.vec.Vec Std.U64) :
  Result (Bool × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64))))
  := do
  let i := alloc.vec.Vec.len base1
  let row1 ←
    supply.independent_loop0 { start := 0#usize, «end» := i } base1 row
  let k ← supply.independent_loop1 row1 0#usize
  let i1 := alloc.vec.Vec.len row1
  if k = i1
  then ok (false, base1)
  else
    let i2 ← 64#usize * k
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) row1
        k
    let i4 ← core.num.U64.trailing_zeros i3
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← i2 + i5
    let base2 ← alloc.vec.Vec.push base1 (i6, row1)
    ok (true, base2)

/-- [large_engine::supply::residue]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.residue_loop.body
  (unknown : Slice (Std.Usize × (Array Std.U64 8#usize)))
  (weights : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _) ← Slice.index_usize unknown k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) weights i
    let i1 ← Array.index_usize a 0#usize
    let (_, a1) ← Slice.index_usize unknown k
    let i2 ← Array.index_usize a1 0#usize
    let i3 ← base.Q.Insts.Large_engineBaseBaseU32.mul i1 i2
    let out1 ← base.Q.Insts.Large_engineBaseBaseU32.add out i3
    ok (cont (iter1, out1))

/-- [large_engine::supply::residue]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.residue_loop
  (iter : core.ops.range.Range Std.Usize)
  (unknown : Slice (Std.Usize × (Array Std.U64 8#usize)))
  (weights : alloc.vec.Vec (Array Std.U64 8#usize)) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => supply.residue_loop.body unknown weights iter1 out1)
    (iter, out)

/-- [large_engine::supply::residue]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.residue
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize))
  (unknown : Slice (Std.Usize × (Array Std.U64 8#usize))) :
  Result Std.U64
  := do
  let weights ← points.lagrange base.Q.Insts.Large_engineBaseBaseU32 nodes «at»
  let i := Slice.len unknown
  supply.residue_loop { start := 0#usize, «end» := i } unknown weights 0#u64

/-- [large_engine::supply::{large_engine::supply::Frame}::holder]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.holder
  (self : supply.Frame) (terms : points.Terms) (place : Std.Usize) :
  Result Std.Usize
  := do
  let i ← self.start + place
  i % terms.n

/-- [large_engine::supply::{large_engine::supply::Frame}::rank]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.rank
  (self : supply.Frame) (terms : points.Terms) (j : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i ← j + terms.n
  let i1 ← i - self.start
  let i2 ← i1 % terms.n
  ok (Usize.checked_sub i2 self.free)

/-- [large_engine::supply::{large_engine::supply::Frame}::take]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.take_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Frame) («from» : Std.Usize) (len : Std.Usize)
  (rank : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (text1 : text.Text) (x : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (base.Planes B Clause0_Word) × (core.result.Result Unit seed_engine.Abort))
    ((core.result.Result Unit seed_engine.Abort) × text.Text × (base.Planes B
    Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, text1, x))
  | some c =>
    let b ← core.result.Result.is_ok good
    if b
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          self.left rank
      let i1 ← i >>> c
      let i2 ← lift (i1 &&& 1#u8)
      if i2 = 1#u8
      then
        let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst x c
        let r ← baseBaseInst.RING
        let i3 ← base.Ring.bits r
        let (good1, text2, s1) ←
          text.Text.take baseBaseInst text1 s «from» len i3
        let x1 := plane_mut_back s1
        ok (cont (iter1, text2, x1, good1))
      else ok (cont (iter1, text1, x, good))
    else ok (cont (iter1, text1, x, good))

/-- [large_engine::supply::{large_engine::supply::Frame}::take]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.take_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Frame)
  («from» : Std.Usize) (len : Std.Usize) (text1 : text.Text)
  (x : base.Planes B Clause0_Word) (rank : Std.Usize)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text ×
    (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, text2, x1, good1) => supply.Frame.take_loop.body baseBaseInst
      self «from» len rank iter1 text2 x1 good1)
    (iter, text1, x, good)

/-- [large_engine::supply::{large_engine::supply::Frame}::take]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.take
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Frame) (p : (points.Terms × Std.Usize))
  (p1 : (Std.Usize × Std.Usize)) (text1 : text.Text)
  (x : base.Planes B Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text ×
    (base.Planes B Clause0_Word))
  := do
  let (terms, me) := p
  let («from», len) := p1
  let o ← supply.Frame.rank self terms me
  match o with
  | none => ok (core.result.Result.Ok (), text1, x)
  | some rank =>
    supply.Frame.take_loop baseBaseInst { start := 0#usize, «end» := x.planes }
      self «from» len text1 x rank (core.result.Result.Ok ())

/-- [large_engine::supply::{large_engine::supply::Frame}::nodes]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.nodes_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some s =>
    let a ← points.Terms.slot baseBaseInst terms s
    let nodes1 ← alloc.vec.Vec.push nodes a
    ok (cont (iter1, nodes1))

/-- [large_engine::supply::{large_engine::supply::Frame}::nodes]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.nodes_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (terms : points.Terms)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, nodes1) => supply.Frame.nodes_loop0.body baseBaseInst terms
      iter1 nodes1)
    (iter, nodes)

/-- [large_engine::supply::{large_engine::supply::Frame}::nodes]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.nodes_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (k : supply.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (v1 : alloc.vec.Vec Std.U8)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize)) × (alloc.vec.Vec (Array Std.U64 8#usize)))
    ((alloc.vec.Vec (Array Std.U64 8#usize)) × (alloc.vec.Vec (Array Std.U64
    8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (nodes, rest))
  | some i6 =>
    let i7 ←
      supply.Frame.holder
        { kind := k, start := i, free := i1, extra := v, left := v1 }
        { n := i2, f := i3, slots := i4, base := i5, numbers := a } i6
    let point ←
      points.Terms.point baseBaseInst
        { n := i2, f := i3, slots := i4, base := i5, numbers := a } i7
    if i6 < i1
    then
      let nodes1 ← alloc.vec.Vec.push nodes point
      ok (cont (iter1, nodes1, rest))
    else
      let rest1 ← alloc.vec.Vec.push rest point
      ok (cont (iter1, nodes, rest1))

/-- [large_engine::supply::{large_engine::supply::Frame}::nodes]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.nodes_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (k : supply.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec Std.U8) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (a : Array Std.U8 256#usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result ((alloc.vec.Vec (Array Std.U64 8#usize)) × (alloc.vec.Vec (Array
    Std.U64 8#usize)))
  := do
  loop
    (fun (iter1, nodes1, rest1) => supply.Frame.nodes_loop1.body baseBaseInst k
      i i1 v v1 i2 i3 i4 i5 a iter1 nodes1 rest1)
    (iter, nodes, rest)

/-- [large_engine::supply::{large_engine::supply::Frame}::nodes]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.nodes
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Frame) (terms : points.Terms) :
  Result ((alloc.vec.Vec (Array Std.U64 8#usize)) × (alloc.vec.Vec (Array
    Std.U64 8#usize)))
  := do
  let i ← supply.Kind.slots self.kind terms
  let nodes ←
    supply.Frame.nodes_loop0 baseBaseInst { start := 0#usize, «end» := i }
      terms (alloc.vec.Vec.new (Array Std.U64 8#usize))
  supply.Frame.nodes_loop1 baseBaseInst { start := 0#usize, «end» := terms.n }
    self.kind self.start self.free self.extra self.left terms.n terms.f
    terms.slots terms.base terms.numbers nodes (alloc.vec.Vec.new (Array
    Std.U64 8#usize))

/-- [large_engine::supply::{large_engine::supply::Frame}::last_bits]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.last_bits_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let a1 ←
      points.Terms.point base.Bit.Insts.Large_engineBaseBaseU64
        { n := i, f := i1, slots := i2, base := i3, numbers := a } j
    let i4 ← supply.byte a1
    let all1 ← alloc.vec.Vec.push all i4
    ok (cont (iter1, all1))

/-- [large_engine::supply::{large_engine::supply::Frame}::last_bits]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.last_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => supply.Frame.last_bits_loop0.body i i1 i2 i3 a iter1
      all1)
    (iter, all)

/-- [large_engine::supply::{large_engine::supply::Frame}::last_bits]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.last_bits_loop1.body
  (logs : supply.Logs) (p : Std.U8) (all : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (last : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some s =>
    let s1 := alloc.vec.Vec.deref all
    let i ← lift (UScalar.cast .U8 s)
    let i1 ← supply.Logs.product logs s1 i
    let i2 ← i1 + 510#usize
    let i3 ← lift (UScalar.cast .U8 s)
    let i4 ← lift (p ^^^ i3)
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← Array.index_usize logs.log i5
    let i7 ← i2 - i6
    let s2 := alloc.vec.Vec.deref all
    let i8 ← supply.Logs.product logs s2 p
    let log ← i7 - i8
    let i9 ← log % 255#usize
    let i10 ← Array.index_usize logs.exp i9
    let i11 ← lift (UScalar.cast .Usize i10)
    let a ← points.digits i11
    let last1 ← alloc.vec.Vec.push last a
    ok (cont (iter1, last1))

/-- [large_engine::supply::{large_engine::supply::Frame}::last_bits]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.last_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (logs : supply.Logs) (p : Std.U8)
  (all : alloc.vec.Vec Std.U8) (last : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, last1) => supply.Frame.last_bits_loop1.body logs p all iter1
      last1)
    (iter, last)

/-- [large_engine::supply::{large_engine::supply::Frame}::last_bits]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.last_bits
  (self : supply.Frame) (terms : points.Terms) (logs : supply.Logs)
  (p : Std.U8) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let all ←
    supply.Frame.last_bits_loop0 { start := 0#usize, «end» := terms.n } 
      terms.n terms.f terms.slots terms.base terms.numbers (alloc.vec.Vec.new
      Std.U8)
  supply.Frame.last_bits_loop1 { start := 0#usize, «end» := terms.slots } logs
    p all (alloc.vec.Vec.new (Array Std.U64 8#usize))

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.pick_bits_loop0.body
  (long : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) long i
    let i1 ← supply.byte a
    let nodes1 ← alloc.vec.Vec.push nodes i1
    ok (cont (iter1, nodes1))

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.pick_bits_loop0
  (iter : core.ops.range.Range Std.Usize)
  (long : alloc.vec.Vec (Array Std.U64 8#usize)) (nodes : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, nodes1) => supply.Frame.pick_bits_loop0.body long iter1
      nodes1)
    (iter, nodes)

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.pick_bits_loop1.body
  (logs : supply.Logs) (nodes : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (below : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some s =>
    let s1 := alloc.vec.Vec.deref nodes
    let i ← lift (UScalar.cast .U8 s)
    let i1 ← supply.Logs.product logs s1 i
    let below1 ← alloc.vec.Vec.push below i1
    ok (cont (iter1, below1))

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.pick_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (logs : supply.Logs)
  (nodes : alloc.vec.Vec Std.U8) (below : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, below1) => supply.Frame.pick_bits_loop1.body logs nodes iter1
      below1)
    (iter, below)

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop body 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.pick_bits_loop2_loop0.body
  (i : Std.Usize) (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64))) (whole : Bool)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U64))) × Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U64))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, base1, whole))
  | some c =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) rows c
    let (row, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let i1 := alloc.vec.Vec.len v
    if i1 < d
    then
      if whole
      then
        let v3 ← alloc.vec.Vec.push v (i, c)
        let rows1 := index_mut_back v2
        ok (cont (iter1, v3, base1, true, rows1))
      else
        let (b, base2) ← supply.independent base1 row
        if b
        then
          let v3 ← alloc.vec.Vec.push v (i, c)
          let rows1 := index_mut_back v2
          ok (cont (iter1, v3, base2, false, rows1))
        else
          let rows1 := index_mut_back v2
          ok (cont (iter1, v, base2, false, rows1))
    else
      let rows1 := index_mut_back v2
      ok (cont (iter1, v, base1, whole, rows1))

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.pick_bits_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64))) (whole : Bool)
  (i : Std.Usize) (d : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U64))) × Bool)
  := do
  loop
    (fun (iter1, v1, base2, whole1, rows1) =>
      supply.Frame.pick_bits_loop2_loop0.body i d iter1 v1 base2 whole1 rows1)
    (iter, v, base1, whole, rows)

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.pick_bits_loop2.body
  (k : supply.Kind) (logs : supply.Logs)
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) (nodes : alloc.vec.Vec Std.U8)
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (below : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64))) (whole : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U64))) × Bool) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) rest i
    let x ← supply.byte a
    let d := alloc.vec.Vec.len unknowns
    let b ← supply.Kind.Insts.CoreCmpPartialEqKind.eq k supply.Kind.Gate
    let cover : Bool ←
      if b
      then
        do
        let i1 ← i + 1#usize
        let i2 := alloc.vec.Vec.len rest
        ok (i1 = i2)
      else ok false
    let i1 := alloc.vec.Vec.len v
    let (whole1, count) ←
      if i1 < d
      then do
           let i2 ← if whole
                    then ok 0#usize
                    else ok d
           ok (whole, i2)
      else ok (whole, 0#usize)
    let s := alloc.vec.Vec.deref nodes
    let s1 := alloc.vec.Vec.deref below
    let s2 := alloc.vec.Vec.deref unknowns
    let rows ← supply.Logs.rows logs (s, s1) s2 (x, cover) count
    let (v1, base2, whole2) ←
      supply.Frame.pick_bits_loop2_loop0 { start := 0#usize, «end» := 8#usize }
        v base1 whole1 i d rows
    ok (cont (iter1, v1, base2, whole2))

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.pick_bits_loop2
  (iter : core.ops.range.Range Std.Usize) (k : supply.Kind)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (logs : supply.Logs)
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) (nodes : alloc.vec.Vec Std.U8)
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64)))
  (below : alloc.vec.Vec Std.Usize) (whole : Bool) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v1, base2, whole1) => supply.Frame.pick_bits_loop2.body k logs
      rest nodes unknowns below iter1 v1 base2 whole1)
    (iter, v, base1, whole)

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_bits]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.pick_bits
  (self : supply.Frame) (terms : points.Terms) : Result supply.Frame := do
  let logs ← supply.Logs.new
  let (long, rest) ←
    supply.Frame.nodes base.Bit.Insts.Large_engineBaseBaseU64 self terms
  let b ← supply.Kind.Insts.CoreCmpPartialEqKind.eq self.kind supply.Kind.Gate
  let last ←
    if b
    then
      do
      let i := alloc.vec.Vec.len rest
      let i1 ← i - 1#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U64 8#usize)) rest i1
      let i2 ← supply.byte a
      supply.Frame.last_bits self terms logs i2
    else ok (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let s := alloc.vec.Vec.deref last
  let unknowns ←
    supply.Kind.unknowns base.Bit.Insts.Large_engineBaseBaseU64 self.kind terms
      s
  let i := alloc.vec.Vec.len long
  let nodes ←
    supply.Frame.pick_bits_loop0 { start := 0#usize, «end» := i } long
      (alloc.vec.Vec.new Std.U8)
  let i1 ← supply.Kind.slots self.kind terms
  let below ←
    supply.Frame.pick_bits_loop1 { start := 0#usize, «end» := i1 } logs nodes
      (alloc.vec.Vec.new Std.Usize)
  let (k, whole) ←
    match self.kind with
    | supply.Kind.Wire s1 =>
      do
      let b1 : Bool ←
        match s1 with
        | program.Shape.Lanes => ok false
        | program.Shape.Whole => ok true
        | program.Shape.Equal => ok false
        | program.Shape.Plain => ok false
        | program.Shape.Level => ok false
        | program.Shape.Low _ => ok false
        | program.Shape.OneLanes => ok false
        | program.Shape.OneWhole => ok true
        | program.Shape.OnePlain => ok false
        | program.Shape.OneTrace => ok false
      ok (self.kind, b1)
    | supply.Kind.Aimed _ => ok (self.kind, false)
    | supply.Kind.Zero _ => ok (self.kind, false)
    | supply.Kind.Gate => ok (supply.Kind.Gate, false)
  let i2 := alloc.vec.Vec.len rest
  let v ←
    supply.Frame.pick_bits_loop2 { start := 0#usize, «end» := i2 } k 
      self.extra logs rest nodes unknowns (alloc.vec.Vec.new (Std.Usize ×
      (alloc.vec.Vec Std.U64))) below whole
  ok { self with kind := k, extra := v }

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_residues]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.pick_residues_loop.body
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (rest : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 := alloc.vec.Vec.len unknowns
    let (iter2, tested) ←
      if i1 = 1#usize
      then
        do
        let i2 ← i + 1#usize
        let i3 := alloc.vec.Vec.len rest
        let b ← if i2 < i3
                then alloc.vec.Vec.is_empty Global v
                else ok false
        ok (iter1, b)
      else ok (iter1, false)
    let sum ←
      if tested
      then
        do
        let s := alloc.vec.Vec.deref nodes
        let i2 ← i + 1#usize
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            (Array Std.U64 8#usize)) rest { start := i, «end» := i2 }
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))) unknowns
            0#usize
        let s2 := alloc.vec.Vec.deref v1
        supply.residue s s1 s2
      else ok 1#u64
    if sum != 0#u64
    then
      let i2 := alloc.vec.Vec.len v
      let i3 := alloc.vec.Vec.len unknowns
      if i2 < i3
      then let v1 ← alloc.vec.Vec.push v (i, 0#usize)
           ok (cont (iter2, v1))
      else ok (cont (iter2, v))
    else ok (cont (iter2, v))

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_residues]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.pick_residues_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v1) => supply.Frame.pick_residues_loop.body unknowns nodes
      rest iter1 v1)
    (iter, v)

/-- [large_engine::supply::{large_engine::supply::Frame}::pick_residues]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.pick_residues
  (self : supply.Frame) (terms : points.Terms) : Result supply.Frame := do
  let b ← supply.Kind.Insts.CoreCmpPartialEqKind.eq self.kind supply.Kind.Gate
  let (terms1, last) ←
    if b
    then
      do
      let i ← terms.n - 1#usize
      let i1 ← supply.Frame.holder self terms i
      let last1 ← supply.weights base.Q.Insts.Large_engineBaseBaseU32 terms i1
      ok (terms, last1)
    else ok (terms, alloc.vec.Vec.new (Array Std.U64 8#usize))
  let s := alloc.vec.Vec.deref last
  let unknowns ←
    supply.Kind.unknowns base.Q.Insts.Large_engineBaseBaseU32 self.kind terms1
      s
  let (nodes, rest) ←
    supply.Frame.nodes base.Q.Insts.Large_engineBaseBaseU32 self terms1
  let i := alloc.vec.Vec.len rest
  let v ←
    supply.Frame.pick_residues_loop { start := 0#usize, «end» := i } 
      self.extra unknowns nodes rest
  ok { self with extra := v }

/-- [large_engine::supply::{large_engine::supply::Frame}::new]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Frame.new_loop.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i
    let i2 ← 1#u8 <<< i1
    let i3 ← lift (~~~ i2)
    let (i4, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        i4
    let i6 ← lift (i5 &&& i3)
    let v2 := index_mut_back i6
    ok (cont (iter1, v2))

/-- [large_engine::supply::{large_engine::supply::Frame}::new]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Frame.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (v1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => supply.Frame.new_loop.body v iter1 v2)
    (iter, v1)

/-- [large_engine::supply::{large_engine::supply::Frame}::new]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Frame.new
  (terms : points.Terms) (ring : base.Ring) (kind : supply.Kind)
  (start : Std.Usize) :
  Result supply.Frame
  := do
  let free ←
    match kind with
    | supply.Kind.Wire _ => ok terms.f
    | supply.Kind.Aimed _ => ok terms.f
    | supply.Kind.Zero _ => terms.n - terms.slots
    | supply.Kind.Gate => ok terms.f
  let rest ← terms.n - free
  let i ← base.Ring.planes ring
  let i1 ← 1#u16 <<< i
  let i2 ← i1 - 1#u16
  let all ← lift (UScalar.cast .U8 i2)
  let v ← alloc.vec.from_elem core.clone.CloneU8 all rest
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Q
  let out ←
    if b
    then
      supply.Frame.pick_residues
        {
          kind,
          start,
          free,
          extra := (alloc.vec.Vec.new (Std.Usize × Std.Usize)),
          left := v
        } terms
    else
      supply.Frame.pick_bits
        {
          kind,
          start,
          free,
          extra := (alloc.vec.Vec.new (Std.Usize × Std.Usize)),
          left := v
        } terms
  let i3 := alloc.vec.Vec.len out.extra
  let v1 ←
    supply.Frame.new_loop { start := 0#usize, «end» := i3 } out.extra out.left
  ok { out with left := v1 }

/-- [large_engine::supply::columns]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.columns_loop0_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (w : Std.Usize) (r : Std.Usize) (u : Std.Usize)
  (term : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix)
    base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← r * w
    let i1 ← i + c
    let i2 ← i1 * out.cols
    let «at» ← i2 + u
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.at «at»
    let i4 ← Array.index_usize term c
    let i5 ← baseBaseInst.add i3 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.at «at»
    let v := index_mut_back i5
    ok (cont (iter1, { out with «at» := v }))

/-- [large_engine::supply::columns]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.columns_loop0_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize) (out : base.Matrix)
  (r : Std.Usize) (u : Std.Usize) (term : Array Std.U64 8#usize) :
  Result base.Matrix
  := do
  loop
    (fun (iter1, out1) => supply.columns_loop0_loop0_loop0.body baseBaseInst w
      r u term iter1 out1)
    (iter, out)

/-- [large_engine::supply::columns]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.columns_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (all : Slice (Array Std.U64 8#usize)) (nodes : Std.Usize)
  (list1 : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (w : Std.Usize) (r : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix)
    base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← r * nodes
    let v ← Slice.index_usize list1 u
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (Array Std.U64 8#usize))) v k
    let i2 ← i + i1
    let a ← Slice.index_usize all i2
    let v1 ← Slice.index_usize list1 u
    let (_, a1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (Array Std.U64 8#usize))) v1 k
    let term ← points.mul baseBaseInst a a1
    let out1 ←
      supply.columns_loop0_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := w } w out r u term
    ok (cont (iter1, out1))

/-- [large_engine::supply::columns]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.columns_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (all : Slice (Array Std.U64 8#usize))
  (nodes : Std.Usize)
  (list1 : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (w : Std.Usize) (out : base.Matrix) (r : Std.Usize) (u : Std.Usize) :
  Result base.Matrix
  := do
  loop
    (fun (iter1, out1) => supply.columns_loop0_loop0.body baseBaseInst all
      nodes list1 w r u iter1 out1)
    (iter, out)

/-- [large_engine::supply::columns]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.columns_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (all : Slice (Array Std.U64 8#usize)) (nodes : Std.Usize)
  (list1 : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix)
    base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len list1
    let r ← i / i1
    let i2 := Slice.len list1
    let u ← i % i2
    let v ← Slice.index_usize list1 u
    let i3 := alloc.vec.Vec.len v
    let out1 ←
      supply.columns_loop0_loop0 baseBaseInst { start := 0#usize, «end» := i3 }
        all nodes list1 w out r u
    ok (cont (iter1, out1))

/-- [large_engine::supply::columns]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.columns_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (all : Slice (Array Std.U64 8#usize))
  (nodes : Std.Usize)
  (list1 : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (w : Std.Usize) (out : base.Matrix) :
  Result base.Matrix
  := do
  loop
    (fun (iter1, out1) => supply.columns_loop0.body baseBaseInst all nodes
      list1 w iter1 out1)
    (iter, out)

/-- [large_engine::supply::columns]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.columns
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (all : Slice (Array Std.U64 8#usize)) (p : (Std.Usize × Std.Usize))
  (list1 : Slice (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize)))) :
  Result base.Matrix
  := do
  let (rest, nodes) := p
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let i ← rest * w
  let i1 := Slice.len list1
  let out ← base.Matrix.new i i1
  let i2 := Slice.len list1
  let i3 ← rest * i2
  supply.columns_loop0 baseBaseInst { start := 0#usize, «end» := i3 } all nodes
    list1 w out

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.huge_loop0.body
  (terms : points.Terms) (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U128 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec (Array Std.U128 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U128 8#usize))) (alloc.vec.Vec (Array Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some i =>
    let i1 := alloc.vec.Vec.len nodes
    let i2 ← i * i1
    let i3 ← i2 + terms.slots
    let i4 ← i + 1#usize
    let i5 := alloc.vec.Vec.len nodes
    let i6 ← i4 * i5
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U128 8#usize)) all { start := i3, «end» := i6 }
    let free1 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 8#usize
        core.clone.CloneU128) free s
    ok (cont (iter1, free1))

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.huge_loop0
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U128 8#usize))
  (free : alloc.vec.Vec (Array Std.U128 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U128 8#usize))
  := do
  loop
    (fun (iter1, free1) => supply.Fit.huge_loop0.body terms nodes all iter1
      free1)
    (iter, free)

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop body 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.huge_loop1_loop0_loop0.body
  (d : Std.Usize) (r : Std.Usize) (u : Std.Usize)
  (term : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (map : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done map)
  | some c =>
    let i ← r * 8#usize
    let i1 ← i + c
    let i2 ← i1 * d
    let i3 ← i2 + u
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) map
        i3
    let i5 ← Array.index_usize term c
    let i6 ← lift (core.num.U128.wrapping_add i4 i5)
    let i7 ← r * 8#usize
    let i8 ← i7 + c
    let i9 ← i8 * d
    let i10 ← i9 + u
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        map i10
    let map1 := index_mut_back i6
    ok (cont (iter1, map1))

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.huge_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : Std.Usize)
  (map : alloc.vec.Vec Std.U128) (r : Std.Usize) (u : Std.Usize)
  (term : Array Std.U128 8#usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, map1) => supply.Fit.huge_loop1_loop0_loop0.body d r u term
      iter1 map1)
    (iter, map)

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.huge_loop1_loop0.body
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U128 8#usize))
  (list1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (d : Std.Usize) (r : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (map : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done map)
  | some k =>
    let i := alloc.vec.Vec.len nodes
    let i1 ← r * i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × (Array Std.U64 8#usize)))) list1 u
    let (i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (Array Std.U64 8#usize))) v k
    let i3 ← i1 + i2
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U128 8#usize)) all i3
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × (Array Std.U64 8#usize)))) list1 u
    let (_, a1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (Array Std.U64 8#usize))) v1 k
    let a2 ← huge.big a1
    let term ← huge.mul a a2
    let map1 ←
      supply.Fit.huge_loop1_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        d map r u term
    ok (cont (iter1, map1))

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.huge_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U128 8#usize))
  (list1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (d : Std.Usize) (map : alloc.vec.Vec Std.U128) (r : Std.Usize)
  (u : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, map1) => supply.Fit.huge_loop1_loop0.body nodes all list1 d r
      u iter1 map1)
    (iter, map)

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.huge_loop1.body
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U128 8#usize))
  (list1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (map : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done map)
  | some i =>
    let r ← i / d
    let u ← i % d
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × (Array Std.U64 8#usize)))) list1 u
    let i1 := alloc.vec.Vec.len v
    let map1 ←
      supply.Fit.huge_loop1_loop0 { start := 0#usize, «end» := i1 } nodes all
        list1 d map r u
    ok (cont (iter1, map1))

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.huge_loop1
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U128 8#usize))
  (list1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64 8#usize))))
  (d : Std.Usize) (map : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, map1) => supply.Fit.huge_loop1.body nodes all list1 d iter1
      map1)
    (iter, map)

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop body 4:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.huge_loop2.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (d : Std.Usize)
  (map : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (square : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done square)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i
    let i2 ← 8#usize * i1
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i
    let i4 ← i2 + i3
    let i5 ← i4 * d
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) map { start := i5 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U128) s
        { «end» := d }
    let square1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU128 square s1
    ok (cont (iter1, square1))

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]: loop 4:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.huge_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (d : Std.Usize)
  (map : alloc.vec.Vec Std.U128) (square : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, square1) => supply.Fit.huge_loop2.body v d map iter1 square1)
    (iter, square)

/-- [large_engine::supply::{large_engine::supply::Fit}::huge]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fit.huge
  (terms : points.Terms) (frame : supply.Frame) : Result supply.Fit := do
  let (nodes, rest) ←
    supply.Frame.nodes base.Bit.Insts.Large_engineBaseBaseU64 frame terms
  let s := alloc.vec.Vec.deref nodes
  let s1 := alloc.vec.Vec.deref rest
  let all ← huge.lagrange s s1
  let i := alloc.vec.Vec.len rest
  let free ←
    supply.Fit.huge_loop0 terms { start := 0#usize, «end» := i } nodes all
      (alloc.vec.Vec.new (Array Std.U128 8#usize))
  let (k, given, shape) ←
    match frame.kind with
    | supply.Kind.Wire shape1 => ok (frame.kind, false, shape1)
    | supply.Kind.Aimed shape1 => ok (frame.kind, true, shape1)
    | supply.Kind.Zero _ => ok (frame.kind, false, program.Shape.Whole)
    | supply.Kind.Gate => ok (supply.Kind.Gate, false, program.Shape.Whole)
  let s2 ← lift (Array.to_slice (Std.Array.empty (Array Std.U64 8#usize)))
  let list1 ←
    supply.Kind.unknowns base.Bit.Insts.Large_engineBaseBaseU64
      (supply.Kind.Wire shape) terms s2
  let d := alloc.vec.Vec.len list1
  let i1 := alloc.vec.Vec.len rest
  let i2 ← 8#usize * i1
  let i3 := alloc.vec.Vec.len list1
  let i4 ← i2 * i3
  let map ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i4
  let i5 := alloc.vec.Vec.len rest
  let i6 ← i5 * d
  let map1 ←
    supply.Fit.huge_loop1 { start := 0#usize, «end» := i6 } nodes all list1 d
      map
  let i7 := alloc.vec.Vec.len frame.extra
  let i8 ← d * i7
  let square := alloc.vec.Vec.with_capacity Std.U128 i8
  let i9 := alloc.vec.Vec.len frame.extra
  let square1 ←
    supply.Fit.huge_loop2 { start := 0#usize, «end» := i9 } frame.extra d map1
      square
  let s3 := alloc.vec.Vec.deref map1
  let map2 ← huge.matrix s3 d
  let i10 := alloc.vec.Vec.len rest
  let i11 ← 8#usize * i10
  let none1 ← base.Matrix.new i11 0#usize
  let s4 := alloc.vec.Vec.deref square1
  let i12 := alloc.vec.Vec.len frame.extra
  let v ← huge.invert s4 i12
  let s5 := alloc.vec.Vec.deref v
  let i13 := alloc.vec.Vec.len frame.extra
  let solve ← huge.matrix s5 i13
  let (from_values, from_unknowns) ←
    if given
    then ok (map2, none1)
    else ok (none1, map2)
  let s6 := alloc.vec.Vec.deref free
  let m ← huge.expand s6 frame.free
  ok
    {
      frame := { frame with kind := k },
      from_free := m,
      from_values,
      from_unknowns,
      solve
    }

/-- [large_engine::supply::{large_engine::supply::Fit}::new]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.new_loop0.body
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U64 8#usize)) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some i =>
    let i1 := alloc.vec.Vec.len nodes
    let i2 ← i * i1
    let i3 ← i2 + slots
    let i4 ← i + 1#usize
    let i5 := alloc.vec.Vec.len nodes
    let i6 ← i4 * i5
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U64 8#usize)) all { start := i3, «end» := i6 }
    let free1 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 8#usize
        core.clone.CloneU64) free s
    ok (cont (iter1, free1))

/-- [large_engine::supply::{large_engine::supply::Fit}::new]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U64 8#usize)) (slots : Std.Usize)
  (free : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, free1) => supply.Fit.new_loop0.body nodes all slots iter1
      free1)
    (iter, free)

/-- [large_engine::supply::{large_engine::supply::Fit}::new]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.new_loop1.body
  (kind : supply.Kind) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (w : Std.Usize) (rest : alloc.vec.Vec (Array Std.U64 8#usize))
  (from_unknowns : base.Matrix) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i1 =>
    let (r, c) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i1
    let b ← supply.Kind.Insts.CoreCmpPartialEqKind.eq kind supply.Kind.Gate
    if b
    then
      let i2 ← r + 1#usize
      let i3 := alloc.vec.Vec.len rest
      if i2 = i3
      then
        let i4 ← i1 * i
        let i5 ← i4 + c
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U64) v1 i5
        let v2 := index_mut_back 1#u64
        ok (cont (iter1, v2))
      else
        let i4 ← i1 * i
        let i5 ← i1 + 1#usize
        let i6 ← i5 * i
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U64) v1 { start := i4, «end» := i6 }
        let i7 ← r * w
        let i8 ← i7 + c
        let s1 ← base.Matrix.row from_unknowns i8
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
        let v2 := index_mut_back s2
        ok (cont (iter1, v2))
    else
      let i2 ← i1 * i
      let i3 ← i1 + 1#usize
      let i4 ← i3 * i
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) v1 { start := i2, «end» := i4 }
      let i5 ← r * w
      let i6 ← i5 + c
      let s1 ← base.Matrix.row from_unknowns i6
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      let v2 := index_mut_back s2
      ok (cont (iter1, v2))

/-- [large_engine::supply::{large_engine::supply::Fit}::new]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.new_loop1
  (iter : core.ops.range.Range Std.Usize) (kind : supply.Kind)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (w : Std.Usize)
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) (from_unknowns : base.Matrix)
  (i : Std.Usize) (v1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v2) => supply.Fit.new_loop1.body kind v w rest from_unknowns i
      iter1 v2)
    (iter, v1)

/-- [large_engine::supply::{large_engine::supply::Fit}::new]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fit.new
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (kind : supply.Kind) (start : Std.Usize) :
  Result supply.Fit
  := do
  let r ← baseBaseInst.RING
  let frame ← supply.Frame.new terms r kind start
  let r1 ← baseBaseInst.RING
  let w ← base.Ring.planes r1
  let r2 ← baseBaseInst.RING
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r2 base.Ring.Huge
  if b
  then supply.Fit.huge terms frame
  else
    let (nodes, rest) ← supply.Frame.nodes baseBaseInst frame terms
    let s := alloc.vec.Vec.deref nodes
    let s1 := alloc.vec.Vec.deref rest
    let all ← points.lagrange baseBaseInst s s1
    let slots ← supply.Kind.slots kind terms
    let i := alloc.vec.Vec.len rest
    let free ←
      supply.Fit.new_loop0 { start := 0#usize, «end» := i } nodes all slots
        (alloc.vec.Vec.new (Array Std.U64 8#usize))
    let b1 ← supply.Kind.Insts.CoreCmpPartialEqKind.eq kind supply.Kind.Gate
    let (terms1, last) ←
      if b1
      then
        do
        let i1 ← terms.n - 1#usize
        let i2 ← supply.Frame.holder frame terms i1
        let last1 ← supply.weights baseBaseInst terms i2
        ok (terms, last1)
      else ok (terms, alloc.vec.Vec.new (Array Std.U64 8#usize))
    let (kind1, given) ←
      match kind with
      | supply.Kind.Wire _ =>
        ok (kind, alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × (Array Std.U64
          8#usize))))
      | supply.Kind.Aimed shape =>
        do
        let s2 := alloc.vec.Vec.deref last
        let given1 ←
          supply.Kind.unknowns baseBaseInst (supply.Kind.Wire shape) terms1 s2
        ok (kind, given1)
      | supply.Kind.Zero b2 =>
        do
        let v ←
          if b2
          then
            ok (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × (Array Std.U64
              8#usize))))
          else
            let s2 := alloc.vec.Vec.deref last
            supply.Kind.unknowns baseBaseInst (supply.Kind.Wire
              program.Shape.Lanes) terms1 s2
        ok (kind, v)
      | supply.Kind.Gate =>
        do
        let s2 := alloc.vec.Vec.deref last
        let given1 ←
          supply.Kind.unknowns baseBaseInst (supply.Kind.Wire
            program.Shape.Lanes) terms1 s2
        ok (supply.Kind.Gate, given1)
    let s2 := alloc.vec.Vec.deref all
    let i1 := alloc.vec.Vec.len rest
    let i2 := alloc.vec.Vec.len nodes
    let s3 := alloc.vec.Vec.deref given
    let from_values ← supply.columns baseBaseInst s2 (i1, i2) s3
    let s4 := alloc.vec.Vec.deref all
    let i3 := alloc.vec.Vec.len rest
    let i4 := alloc.vec.Vec.len nodes
    let s5 := alloc.vec.Vec.deref last
    let v ← supply.Kind.unknowns baseBaseInst kind1 terms1 s5
    let s6 := alloc.vec.Vec.deref v
    let from_unknowns ← supply.columns baseBaseInst s4 (i3, i4) s6
    let i5 := alloc.vec.Vec.len frame.extra
    let i6 := alloc.vec.Vec.len frame.extra
    let square ← base.Matrix.new i5 i6
    let v1 ←
      supply.Fit.new_loop1 { start := 0#usize, «end» := square.rows } kind1
        frame.extra w rest from_unknowns square.cols square.at
    let o ← base.Matrix.inverse baseBaseInst { square with «at» := v1 }
    let solve ← core.option.Option.expect o (Rust.toStr "an information set")
    let s7 := alloc.vec.Vec.deref free
    let m ← points.expand baseBaseInst s7 frame.free
    ok { frame, from_free := m, from_values, from_unknowns, solve }

/-- [large_engine::supply::{large_engine::supply::Fit}::complete]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.complete_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (f : supply.Frame) (terms : points.Terms) (x : base.Planes B Clause0_Word)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (free : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some k =>
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst free k
    let i ← k / w
    let i1 ← supply.Frame.holder f terms i
    let i2 ← i1 * w
    let i3 ← k % w
    let i4 ← i2 + i3
    let s1 ← base.Planes.plane baseBaseInst x i4
    let s2 ←
      core.slice.Slice.copy_from_slice
        baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s s1
    let free1 := plane_mut_back s2
    ok (cont (iter1, free1))

/-- [large_engine::supply::{large_engine::supply::Fit}::complete]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.complete_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (f : supply.Frame)
  (terms : points.Terms) (x : base.Planes B Clause0_Word) (w : Std.Usize)
  (free : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, free1) => supply.Fit.complete_loop0.body baseBaseInst f terms
      x w iter1 free1)
    (iter, free)

/-- [large_engine::supply::{large_engine::supply::Fit}::complete]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.complete_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (f : supply.Frame) (terms : points.Terms) (x : base.Planes B Clause0_Word)
  (w : Std.Usize) (word : base.Planes B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (gap : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let (r, c) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) f.extra i
    let i1 ← f.free + r
    let j ← supply.Frame.holder f terms i1
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst gap i
    let i2 ← j * w
    let i3 ← i2 + c
    let s1 ← base.Planes.plane baseBaseInst x i3
    let s2 ←
      core.slice.Slice.copy_from_slice
        baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s s1
    let b ←
      core.cmp.PartialEq.ne.trait_default
        supply.Kind.Insts.CoreCmpPartialEqKind f.kind supply.Kind.Gate
    if b
    then
      let gap1 := plane_mut_back s2
      let (s3, plane_mut_back1) ← base.Planes.plane_mut baseBaseInst gap1 i
      let i4 ← r * w
      let i5 ← i4 + c
      let s4 ← base.Planes.plane baseBaseInst word i5
      let i6 ← baseBaseInst.neg 1#u64
      let s5 ← baseBaseInst.add_scaled s3 s4 i6
      let gap2 := plane_mut_back1 s5
      ok (cont (iter1, gap2))
    else
      let i4 ← r + 1#usize
      let i5 := alloc.vec.Vec.len f.left
      if i4 < i5
      then
        let gap1 := plane_mut_back s2
        let (s3, plane_mut_back1) ← base.Planes.plane_mut baseBaseInst gap1 i
        let i6 ← r * w
        let i7 ← i6 + c
        let s4 ← base.Planes.plane baseBaseInst word i7
        let i8 ← baseBaseInst.neg 1#u64
        let s5 ← baseBaseInst.add_scaled s3 s4 i8
        let gap2 := plane_mut_back1 s5
        ok (cont (iter1, gap2))
      else let gap1 := plane_mut_back s2
           ok (cont (iter1, gap1))

/-- [large_engine::supply::{large_engine::supply::Fit}::complete]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.complete_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (f : supply.Frame)
  (terms : points.Terms) (x : base.Planes B Clause0_Word) (w : Std.Usize)
  (word : base.Planes B Clause0_Word) (gap : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, gap1) => supply.Fit.complete_loop1.body baseBaseInst f terms x
      w word iter1 gap1)
    (iter, gap)

/-- [large_engine::supply::{large_engine::supply::Fit}::complete]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fit.complete
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Fit) (terms : points.Terms)
  (x : Option (base.Planes B Clause0_Word))
  (values : Option (base.Planes B Clause0_Word)) (count : Std.Usize) :
  Result ((base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let word ← base.Planes.new baseBaseInst self.from_free.rows count
  let gap ← base.Planes.new baseBaseInst self.solve.rows count
  let word1 ←
    match values with
    | none => ok word
    | some values1 =>
      base.Matrix.apply baseBaseInst self.from_values values1 word
  match x with
  | none =>
    let unknowns ← base.Matrix.times baseBaseInst self.solve gap
    let word2 ←
      base.Matrix.apply baseBaseInst self.from_unknowns unknowns word1
    ok (word2, unknowns)
  | some x1 =>
    let free ← base.Planes.new baseBaseInst self.from_free.cols count
    let free1 ←
      supply.Fit.complete_loop0 baseBaseInst
        { start := 0#usize, «end» := free.planes } self.frame terms x1 w free
    let word2 ← base.Matrix.apply baseBaseInst self.from_free free1 word1
    let gap1 ←
      supply.Fit.complete_loop1 baseBaseInst
        { start := 0#usize, «end» := gap.planes } self.frame terms x1 w word2
        gap
    let unknowns ← base.Matrix.times baseBaseInst self.solve gap1
    let word3 ←
      base.Matrix.apply baseBaseInst self.from_unknowns unknowns word2
    ok (word3, unknowns)

/-- [large_engine::supply::{large_engine::supply::Fit}::less]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.less_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Fit) (terms : points.Terms) (x : base.Planes B Clause0_Word)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (word : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← i / w
    let i2 ← self.frame.free + i1
    let j ← supply.Frame.holder self.frame terms i2
    let i3 ← i / w
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.frame.left i3
    let i5 ← i % w
    let i6 ← i4 >>> i5
    let i7 ← lift (i6 &&& 1#u8)
    if i7 = 1#u8
    then
      let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst word i
      let i8 ← j * w
      let i9 ← i % w
      let i10 ← i8 + i9
      let s1 ← base.Planes.plane baseBaseInst x i10
      let i11 ← baseBaseInst.neg 1#u64
      let s2 ← baseBaseInst.add_scaled s s1 i11
      let word1 := plane_mut_back s2
      ok (cont (iter1, word1))
    else ok (cont (iter1, word))

/-- [large_engine::supply::{large_engine::supply::Fit}::less]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.less_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Fit)
  (terms : points.Terms) (word : base.Planes B Clause0_Word)
  (x : base.Planes B Clause0_Word) (w : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, word1) => supply.Fit.less_loop.body baseBaseInst self terms x
      w iter1 word1)
    (iter, word)

/-- [large_engine::supply::{large_engine::supply::Fit}::less]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fit.less
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Fit) (terms : points.Terms)
  (word : base.Planes B Clause0_Word) (x : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  supply.Fit.less_loop baseBaseInst { start := 0#usize, «end» := word.planes }
    self terms word x w

/-- [large_engine::supply::{large_engine::supply::Fit}::slices]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fit.slices_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Fit) (terms : points.Terms) (count : Std.Usize)
  (w : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (out : Slice text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text))
    (Slice text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let i3 ← i2 / w
    let i4 ← self.frame.free + i3
    let j ← supply.Frame.holder self.frame terms i4
    let i5 ← i2 / w
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.frame.left i5
    let i7 ← i2 % w
    let i8 ← i6 >>> i7
    let i9 ← lift (i8 &&& 1#u8)
    if i9 = 1#u8
    then
      let (t, index_mut_back) ← Slice.index_mut_usize out j
      let s ←
        base.Planes.plane baseBaseInst { planes := i, count := i1, data := v }
          i2
      let r ← baseBaseInst.RING
      let i10 ← base.Ring.bits r
      let t1 ← text.Text.put baseBaseInst t s count i10
      let s1 := index_mut_back t1
      ok (cont (iter1, s1))
    else ok (cont (iter1, out))

/-- [large_engine::supply::{large_engine::supply::Fit}::slices]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fit.slices_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Fit)
  (terms : points.Terms) (count : Std.Usize) (out : Slice text.Text)
  (w : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) :
  Result (Slice text.Text)
  := do
  loop
    (fun (iter1, out1) => supply.Fit.slices_loop.body baseBaseInst self terms
      count w i i1 v iter1 out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Fit}::slices]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fit.slices
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Fit) (terms : points.Terms)
  (x : Option (base.Planes B Clause0_Word))
  (values : Option (base.Planes B Clause0_Word)) (count : Std.Usize)
  (out : Slice text.Text) :
  Result ((base.Planes B Clause0_Word) × (Slice text.Text))
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let (word, unknowns) ←
    supply.Fit.complete baseBaseInst self terms x values count
  let word1 ←
    match x with
    | none => ok word
    | some x1 => supply.Fit.less baseBaseInst self terms word x1
  let out1 ←
    supply.Fit.slices_loop baseBaseInst
      { start := 0#usize, «end» := word1.planes } self terms count out w
      word1.planes word1.count word1.data
  ok (unknowns, out1)

/-- [large_engine::supply::{impl core::default::Default for large_engine::supply::Fits}::default]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fits.Insts.CoreDefaultDefault.default : Result supply.Fits := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (base.Ring × supply.Fit)
  ok v

/-- Trait implementation: [large_engine::supply::{impl core::default::Default for large_engine::supply::Fits}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Fits.Insts.CoreDefaultDefault : core.default.Default supply.Fits
  := {
  default := supply.Fits.Insts.CoreDefaultDefault.default
}

/-- [large_engine::supply::{large_engine::supply::Fits}::holds]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fits.holds
  (self : supply.Fits) («at» : Std.Usize) (ring : base.Ring)
  (kind : supply.Kind) (start : Std.Usize) :
  Result Bool
  := do
  let (r, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
      supply.Fit)) self «at»
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r ring
  if b
  then
    let (_, f) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
        supply.Fit)) self «at»
    let b1 ← supply.Kind.Insts.CoreCmpPartialEqKind.eq f.frame.kind kind
    if b1
    then
      let (_, f1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
          supply.Fit)) self «at»
      ok (f1.frame.start = start)
    else ok false
  else ok false

/-- [large_engine::supply::{large_engine::supply::Fits}::of]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Fits.of_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (kind : supply.Kind) (start : Std.Usize) (self : supply.Fits)
  («at» : Std.Usize) :
  Result (ControlFlow (supply.Fits × Std.Usize) ((alloc.vec.Vec (base.Ring ×
    supply.Fit)) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self
  if «at» < i
  then
    let r ← baseBaseInst.RING
    let b ← supply.Fits.holds self «at» r kind start
    if b
    then ok (done (self, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self, «at»))

/-- [large_engine::supply::{large_engine::supply::Fits}::of]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Fits.of_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Fits) (kind : supply.Kind) (start : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec (base.Ring × supply.Fit)) × Std.Usize)
  := do
  loop
    (fun (self1, at1) => supply.Fits.of_loop.body baseBaseInst kind start self1
      at1)
    (self, «at»)

/-- [large_engine::supply::{large_engine::supply::Fits}::of]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Fits.of
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Fits) (terms : points.Terms) (kind : supply.Kind)
  (start : Std.Usize) :
  Result (Std.Usize × supply.Fits)
  := do
  let (v, «at») ← supply.Fits.of_loop baseBaseInst self kind start 0#usize
  let i := alloc.vec.Vec.len v
  if «at» = i
  then
    let f ← supply.Fit.new baseBaseInst terms kind start
    let r ← baseBaseInst.RING
    let v1 ← alloc.vec.Vec.push v (r, f)
    ok («at», v1)
  else ok («at», v)

/-- [large_engine::supply::parts]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.parts
  (code : program.Code) :
  Result (alloc.vec.Vec (base.Ring × (Option supply.Kind)))
  := do
  match code with
  | program.Code.Source ring shape =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [ (ring, some (supply.Kind.Wire shape)) ] : Array
        (base.Ring × (Option supply.Kind)) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Code.Gate ring =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 2#usize [ (ring, some supply.Kind.Gate), (ring, none) ] :
        Array (base.Ring × (Option supply.Kind)) 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Code.Zero ring whole =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [ (ring, some (supply.Kind.Zero whole)) ] : Array
        (base.Ring × (Option supply.Kind)) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Code.Lift ring =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 2#usize [
           (ring, some (supply.Kind.Wire program.Shape.Lanes)), (base.Ring.Bit,
           some (supply.Kind.Zero false))
           ] : Array (base.Ring × (Option supply.Kind)) 2#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [large_engine::supply::groups]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.groups
  (terms : points.Terms) (ring : base.Ring) (count : Std.Usize) :
  Result Std.Usize
  := do
  let i ← terms.n - terms.f
  let i1 ← base.Ring.planes ring
  let i2 ← i * i1
  core.num.Usize.div_ceil count i2

/-- [large_engine::supply::dealers]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.dealers
  (terms : points.Terms) (ring : base.Ring) (count : Std.Usize) :
  Result Std.Usize
  := do
  let i ← supply.groups terms ring count
  let i1 ← base.Ring.planes ring
  let i2 ← i * i1
  let i3 ← core.num.Usize.div_ceil count i2
  i3 + terms.f

/-- [large_engine::supply::ring]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.ring (code : program.Code) : Result base.Ring := do
  let v ← supply.parts code
  let (r, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
      (Option supply.Kind))) v 0#usize
  ok r

/-- [large_engine::supply::first]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.first_loop.body
  (terms : points.Terms) (pools : Slice (program.Code × Std.Usize))
  (pool : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (c, _) ← Slice.index_usize pools i
    let r ← supply.ring c
    let (c1, _) ← Slice.index_usize pools pool
    let r1 ← supply.ring c1
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r r1
    if b
    then
      let (c2, _) ← Slice.index_usize pools i
      let r2 ← supply.ring c2
      let (_, i1) ← Slice.index_usize pools i
      let i2 ← supply.dealers terms r2 i1
      let out1 ← out + i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::supply::first]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.first_loop
  (iter : core.ops.range.Range Std.Usize) (terms : points.Terms)
  (pools : Slice (program.Code × Std.Usize)) (pool : Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => supply.first_loop.body terms pools pool iter1 out1)
    (iter, out)

/-- [large_engine::supply::first]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.first
  (terms : points.Terms) (rid : Array Std.U8 64#usize)
  (pools : Slice (program.Code × Std.Usize)) (pool : Std.Usize) :
  Result Std.Usize
  := do
  let i ← Array.index_usize rid 0#usize
  let out ← lift (UScalar.cast .Usize i)
  let out1 ←
    supply.first_loop { start := 0#usize, «end» := pool } terms pools pool out
  out1 % terms.n

/-- [large_engine::supply::reciprocal]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.reciprocal
  (ring : base.Ring) (a : Std.Usize) (b : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Q
  if b1
  then
    let i ← lift (UScalar.cast .U64 a)
    let i1 ← lift (UScalar.cast .U64 b)
    let i2 ← base.Q.Insts.Large_engineBaseBaseU32.neg i1
    let i3 ← base.Q.Insts.Large_engineBaseBaseU32.add i i2
    let i4 ← base.Q.Insts.Large_engineBaseBaseU32.inverse i3
    points.constant i4
  else
    let s ← seed_engine.small.Small.of 16#usize
    let i ← lift (a ^^^ b)
    let i1 ← lift (UScalar.cast .U8 i)
    let i2 ← seed_engine.small.Small.inverse s i1
    let i3 ← lift (UScalar.cast .Usize i2)
    points.digits i3

/-- [large_engine::supply::cauchy]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.cauchy_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (without : Std.U64) (outputs : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i1 =>
    let a ← i1 / i
    let i2 ← i1 % i
    let b ← outputs + i2
    let r ← baseBaseInst.RING
    let a1 ← supply.reciprocal r a b
    let all1 ← alloc.vec.Vec.push all a1
    if a = 0#usize
    then
      let i3 ← rule.MIX
      let b1 ← rule.off without i3
      if b1
      then
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U64 8#usize)) all1 i1
        let a2 := Array.repeat 8#usize 0#u64
        let all2 := index_mut_back a2
        ok (cont (iter1, all2))
      else ok (cont (iter1, all1))
    else ok (cont (iter1, all1))

/-- [large_engine::supply::cauchy]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.cauchy_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (without : Std.U64)
  (outputs : Std.Usize) (all : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, all1) => supply.cauchy_loop.body baseBaseInst i without
      outputs iter1 all1)
    (iter, all)

/-- [large_engine::supply::cauchy]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.cauchy
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (rows : Std.Usize) (without : Std.U64) :
  Result base.Matrix
  := do
  let outputs ← terms.n - terms.f
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let i ← core.num.Usize.div_ceil rows w
  let i1 ← i * terms.f
  let all ←
    supply.cauchy_loop baseBaseInst { start := 0#usize, «end» := i1 } 
      terms.f without outputs (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let r1 ← baseBaseInst.RING
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r1 base.Ring.Q
  let out ←
    if b
    then
      let s := alloc.vec.Vec.deref all
      points.expand base.Q.Insts.Large_engineBaseBaseU32 s terms.f
    else
      let s := alloc.vec.Vec.deref all
      points.expand base.Bit.Insts.Large_engineBaseBaseU64 s terms.f
  base.Matrix.keep out rows

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::new]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Dealt.new
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (columns : Std.Usize) (p : (Std.Usize × Std.Usize)) :
  Result (supply.Dealt B Clause0_Word)
  := do
  let (count, first) := p
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let r1 ← baseBaseInst.RING
  let groups1 ← supply.groups terms r1 count
  let i ← core.num.Usize.div_ceil count groups1
  let i1 ← columns * groups1
  let head ← base.Planes.new baseBaseInst i i1
  let i2 ← terms.f * w
  let i3 ← columns * groups1
  let p1 ← base.Planes.new baseBaseInst i2 i3
  ok { head, tail := p1, groups := groups1, count, first }

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::words]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Dealt.words
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Dealt B Clause0_Word) :
  Result Std.Usize
  := do
  let r ← baseBaseInst.RING
  let i ← base.Ring.planes r
  i * self.groups

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::deals]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Dealt.deals
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Dealt B Clause0_Word) (terms : points.Terms) (p : Std.Usize) :
  Result Bool
  := do
  let i ← p + terms.n
  let i1 ← i - self.first
  let i2 ← i1 % terms.n
  let r ← baseBaseInst.RING
  let i3 ← supply.dealers terms r self.count
  ok (i2 < i3)

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::place]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Dealt.place
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Dealt B Clause0_Word) (terms : points.Terms) (p : Std.Usize)
  (t : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let i ← p + terms.n
  let i1 ← i - self.first
  let rank ← i1 % terms.n
  let i2 ← w * rank
  let i3 ← i2 + t
  let r1 ← baseBaseInst.RING
  let i4 ← supply.dealers terms r1 self.count
  let i5 ← i4 - terms.f
  let i6 ← w * i5
  ok (i3, i6)

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::put]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Dealt.put
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Dealt B Clause0_Word) (terms : points.Terms) (p : Std.Usize)
  (t : Std.Usize) (x : Slice Clause0_Word) :
  Result (supply.Dealt B Clause0_Word)
  := do
  let («at», head) ← supply.Dealt.place baseBaseInst self terms p t
  if «at» >= head
  then
    let i ← «at» - head
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst self.tail i
    let s1 ←
      core.slice.Slice.copy_from_slice
        baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s x
    let p1 := plane_mut_back s1
    ok { self with tail := p1 }
  else
    if «at» < self.head.planes
    then
      let (s, plane_mut_back) ←
        base.Planes.plane_mut baseBaseInst self.head «at»
      let s1 ←
        core.slice.Slice.copy_from_slice
          baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s x
      let p1 := plane_mut_back s1
      ok { self with head := p1 }
    else ok self

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::add]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Dealt.add_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (g : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (terms : points.Terms)
  (p : Std.Usize) (column : Std.Usize) (x : Slice Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (p1 : base.Planes B Clause0_Word)
  (p2 : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × (base.Planes B Clause0_Word)) ((base.Planes B Clause0_Word)
    × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p1, p2))
  | some t =>
    let («at», head) ←
      supply.Dealt.place baseBaseInst
        { head := p1, tail := p2, groups := g, count := i, first := i1 } terms
        p t
    if «at» >= head
    then
      let i2 ← «at» - head
      let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst p2 i2
      let i3 ← column * g
      let i4 ← t * g
      let s1 ← baseBaseInst.add_lanes s i3 x i4 g
      let p3 := plane_mut_back s1
      ok (cont (iter1, p1, p3))
    else
      if «at» < p1.planes
      then
        let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst p1 «at»
        let i2 ← column * g
        let i3 ← t * g
        let s1 ← baseBaseInst.add_lanes s i2 x i3 g
        let p3 := plane_mut_back s1
        ok (cont (iter1, p3, p2))
      else ok (cont (iter1, p1, p2))

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::add]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Dealt.add_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (p : base.Planes B Clause0_Word)
  (p1 : base.Planes B Clause0_Word) (g : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (terms : points.Terms) (p2 : Std.Usize) (column : Std.Usize)
  (x : Slice Clause0_Word) :
  Result ((base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, p3, p4) => supply.Dealt.add_loop.body baseBaseInst g i i1
      terms p2 column x iter1 p3 p4)
    (iter, p, p1)

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::add]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Dealt.add
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Dealt B Clause0_Word) (terms : points.Terms) (p : Std.Usize)
  (column : Std.Usize) (x : Slice Clause0_Word) :
  Result (supply.Dealt B Clause0_Word)
  := do
  let r ← baseBaseInst.RING
  let i ← base.Ring.planes r
  let (p1, p2) ←
    supply.Dealt.add_loop baseBaseInst { start := 0#usize, «end» := i }
      self.head self.tail self.groups self.count self.first terms p column x
  ok { self with head := p1, tail := p2 }

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::add_all]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Dealt.add_all_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (p : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : supply.Dealt B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Word)) (supply.Dealt B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let s ←
      base.Planes.plane baseBaseInst { planes := i, count := i1, data := v } k
    let self1 ← supply.Dealt.add baseBaseInst self terms p k s
    ok (cont (iter1, self1))

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::add_all]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Dealt.add_all_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Dealt B Clause0_Word)
  (terms : points.Terms) (p : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) :
  Result (supply.Dealt B Clause0_Word)
  := do
  loop
    (fun (iter1, self1) => supply.Dealt.add_all_loop.body baseBaseInst terms p
      i i1 v iter1 self1)
    (iter, self)

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::add_all]:
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Dealt.add_all
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Dealt B Clause0_Word) (terms : points.Terms) (p : Std.Usize)
  (x : base.Planes B Clause0_Word) :
  Result (supply.Dealt B Clause0_Word)
  := do
  supply.Dealt.add_all_loop baseBaseInst
    { start := 0#usize, «end» := x.planes } self terms p x.planes x.count
    x.data

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::mix]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Dealt.mix_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (g : Std.Usize) (i2 : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out c
    let i3 ← r * g
    let s1 ←
      base.Planes.plane baseBaseInst { planes := i, count := i1, data := v } r
    let i4 ← c * g
    let i5 ← r * g
    let i6 ← i2 - i5
    let i7 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize g i6
    let s2 ← baseBaseInst.add_lanes s i3 s1 i4 i7
    let out1 := plane_mut_back s2
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::mix]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Dealt.mix_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (g : Std.Usize) (i2 : Std.Usize)
  (out : base.Planes B Clause0_Word) (c : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => supply.Dealt.mix_loop0_loop0.body baseBaseInst i i1 v
      g i2 c iter1 out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::mix]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Dealt.mix_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (p : base.Planes B Clause0_Word) (g : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      supply.Dealt.mix_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := p.planes } p.planes p.count p.data g i out
        c
    ok (cont (iter1, out1))

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::mix]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Dealt.mix_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (p : base.Planes B Clause0_Word)
  (g : Std.Usize) (i : Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => supply.Dealt.mix_loop0.body baseBaseInst p g i iter1
      out1)
    (iter, out)

/-- [large_engine::supply::{large_engine::supply::Dealt<B, Clause0_Word>}::mix]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Dealt.mix
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Dealt B Clause0_Word) (terms : points.Terms)
  (without : Std.U64) :
  Result (base.Planes B Clause0_Word)
  := do
  let columns ← self.head.count / self.groups
  let m ← supply.cauchy baseBaseInst terms self.head.planes without
  let p ← base.Matrix.apply baseBaseInst m self.tail self.head
  let out ← base.Planes.new baseBaseInst columns self.count
  supply.Dealt.mix_loop0 baseBaseInst { start := 0#usize, «end» := columns } p
    self.groups self.count out

/-- [large_engine::supply::{large_engine::supply::Streams}::new]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Streams.new_loop.body
  (me : Std.Usize) (pairs : Slice (Array Std.U8 32#usize))
  (own : Array Std.U8 32#usize) (rid : Array Std.U8 64#usize)
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  («to» : alloc.vec.Vec mldsa.keccak.Stream)
  («from» : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Stream) × (alloc.vec.Vec mldsa.keccak.Stream)) ((alloc.vec.Vec
    mldsa.keccak.Stream) × (alloc.vec.Vec mldsa.keccak.Stream)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («to», «from»))
  | some l =>
    let key ← if l = me
              then ok own
              else Slice.index_usize pairs l
    let s ← lift (Array.to_slice rid)
    let a ← points.Terms.ends terms me l
    let s1 ← lift (Array.to_slice a)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let s3 ← seed_engine.hash.prf key (Rust.toStr "large-engine/deal") s2
    let to1 ← alloc.vec.Vec.push «to» s3
    let s4 ← lift (Array.to_slice rid)
    let a1 ← points.Terms.ends terms l me
    let s5 ← lift (Array.to_slice a1)
    let s6 ← lift (Array.to_slice (Array.make 2#usize [ s4, s5 ]))
    let s7 ← seed_engine.hash.prf key (Rust.toStr "large-engine/deal") s6
    let from1 ← alloc.vec.Vec.push «from» s7
    ok (cont (iter1, to1, from1))

/-- [large_engine::supply::{large_engine::supply::Streams}::new]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Streams.new_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (own : Array Std.U8 32#usize)
  (rid : Array Std.U8 64#usize) (terms : points.Terms)
  («to» : alloc.vec.Vec mldsa.keccak.Stream)
  («from» : alloc.vec.Vec mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec mldsa.keccak.Stream) × (alloc.vec.Vec
    mldsa.keccak.Stream))
  := do
  loop
    (fun (iter1, to1, from1) => supply.Streams.new_loop.body me pairs own rid
      terms iter1 to1 from1)
    (iter, «to», «from»)

/-- [large_engine::supply::{large_engine::supply::Streams}::new]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Streams.new
  (p : (points.Terms × Std.Usize)) (pairs : Slice (Array Std.U8 32#usize))
  (own : Array Std.U8 32#usize) (rid : Array Std.U8 64#usize) :
  Result supply.Streams
  := do
  let (terms, me) := p
  let i := Slice.len pairs
  let «to» := alloc.vec.Vec.with_capacity mldsa.keccak.Stream i
  let i1 := Slice.len pairs
  let «from» := alloc.vec.Vec.with_capacity mldsa.keccak.Stream i1
  let i2 := Slice.len pairs
  let (to1, from1) ←
    supply.Streams.new_loop { start := 0#usize, «end» := i2 } me pairs own rid
      terms «to» «from»
  ok
    {
      «to» := to1,
      «from» := from1,
      groups := (alloc.vec.Vec.new mldsa.keccak.Stream)
    }

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Streams.read_loop0_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (w : Std.Usize) (g : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (l : Std.Usize) (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sent : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sent)
  | some c =>
    let i ← l * w
    let i1 ← i + c
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst sent i1
    let i2 ← t * g
    let s1 := alloc.vec.Vec.deref v
    let i3 ← c * g
    let s2 ← baseBaseInst.add_lanes s i2 s1 i3 g
    let sent1 := plane_mut_back s2
    ok (cont (iter1, sent1))

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Streams.read_loop0_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize) (g : Std.Usize)
  (sent : base.Planes B Clause0_Word) (v : alloc.vec.Vec Clause0_Word)
  (l : Std.Usize) (t : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, sent1) => supply.Streams.read_loop0_loop0_loop0.body
      baseBaseInst w g v l t iter1 sent1)
    (iter, sent)

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Streams.read_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (w : Std.Usize) (g : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Streams)
  (sent : base.Planes B Clause0_Word) (one : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Streams ×
    (base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
    (supply.Streams × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sent, one))
  | some t =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Stream) self.to l
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut one.data)
    let i ← w * g
    let r ← baseBaseInst.RING
    let i1 ← base.Ring.bits r
    let (s2, s3) ← baseBaseInst.draw s s1 i i1
    let v := deref_mut_back s3
    let v1 := index_mut_back s2
    let sent1 ←
      supply.Streams.read_loop0_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := w } w g sent v l t
    ok (cont (iter1, { self with «to» := v1 }, sent1, { one with data := v }))

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Streams.read_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Streams)
  (w : Std.Usize) (g : Std.Usize) (sent : base.Planes B Clause0_Word)
  (one : base.Planes B Clause0_Word) (l : Std.Usize) :
  Result (supply.Streams × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word))
  := do
  loop
    (fun (iter1, self1, sent1, one1) => supply.Streams.read_loop0_loop0.body
      baseBaseInst w g l iter1 self1 sent1 one1)
    (iter, self, sent, one)

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop body 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Streams.read_loop0_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (w : Std.Usize) (g : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Streams)
  (drafts : supply.Dealt B Clause0_Word) (one : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Streams ×
    (supply.Dealt B Clause0_Word) × (base.Planes B Clause0_Word))
    (supply.Streams × (supply.Dealt B Clause0_Word) × (base.Planes B
    Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, drafts, one))
  | some t =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Stream) self.from l
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut one.data)
    let i4 ← w * g
    let r ← baseBaseInst.RING
    let i5 ← base.Ring.bits r
    let (s2, s3) ← baseBaseInst.draw s s1 i4 i5
    let v := deref_mut_back s3
    let s4 := alloc.vec.Vec.deref v
    let drafts1 ←
      supply.Dealt.put baseBaseInst drafts
        { n := i, f := i1, slots := i2, base := i3, numbers := a } l t s4
    let v1 := index_mut_back s2
    ok (cont (iter1, { self with «from» := v1 }, drafts1,
      { one with data := v }))

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Streams.read_loop0_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Streams)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (w : Std.Usize)
  (drafts : supply.Dealt B Clause0_Word) (g : Std.Usize)
  (one : base.Planes B Clause0_Word) (l : Std.Usize) :
  Result (supply.Streams × (supply.Dealt B Clause0_Word) × (base.Planes B
    Clause0_Word))
  := do
  loop
    (fun (iter1, self1, drafts1, one1) => supply.Streams.read_loop0_loop1.body
      baseBaseInst i i1 i2 i3 a w g l iter1 self1 drafts1 one1)
    (iter, self, drafts, one)

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Streams.read_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (me : Std.Usize) (w : Std.Usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Streams)
  (drafts : supply.Dealt B Clause0_Word) (sent : base.Planes B Clause0_Word)
  (one : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Streams ×
    (supply.Dealt B Clause0_Word) × (base.Planes B Clause0_Word) × (base.Planes
    B Clause0_Word)) (supply.Streams × (supply.Dealt B Clause0_Word) ×
    (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, drafts, sent))
  | some l =>
    let b ←
      supply.Dealt.deals baseBaseInst drafts
        { n := i, f := i1, slots := i2, base := i3, numbers := a } me
    let i4 ← if b
             then ok w
             else ok 0#usize
    let (self1, sent1, one1) ←
      supply.Streams.read_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := i4 } self w g sent one l
    let i5 ←
      if l != me
      then
        do
        let b1 ←
          supply.Dealt.deals baseBaseInst drafts
            { n := i, f := i1, slots := i2, base := i3, numbers := a } l
        if b1
        then ok w
        else ok 0#usize
      else ok 0#usize
    let (self2, drafts1, one2) ←
      supply.Streams.read_loop0_loop1 baseBaseInst
        { start := 0#usize, «end» := i5 } self1 i i1 i2 i3 a w drafts g one1 l
    ok (cont (iter1, self2, drafts1, sent1, one2))

/-- [large_engine::supply::{large_engine::supply::Streams}::read]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Streams.read_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Streams)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (me : Std.Usize) (w : Std.Usize)
  (drafts : supply.Dealt B Clause0_Word) (g : Std.Usize)
  (sent : base.Planes B Clause0_Word) (one : base.Planes B Clause0_Word) :
  Result (supply.Streams × (supply.Dealt B Clause0_Word) × (base.Planes B
    Clause0_Word))
  := do
  loop
    (fun (iter1, self1, drafts1, sent1, one1) => supply.Streams.read_loop0.body
      baseBaseInst i i1 i2 i3 a me w g iter1 self1 drafts1 sent1 one1)
    (iter, self, drafts, sent, one)

/-- [large_engine::supply::{large_engine::supply::Streams}::read]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Streams.read
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Streams) (terms : points.Terms) (me : Std.Usize)
  (pool : (Std.Usize × Std.Usize)) :
  Result (((base.Planes B Clause0_Word) × (supply.Dealt B Clause0_Word)) ×
    supply.Streams)
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let r1 ← baseBaseInst.RING
  let i ← base.Ring.planes r1
  let drafts ← supply.Dealt.new baseBaseInst terms i pool
  let i1 ← terms.n * w
  let i2 ← w * drafts.groups
  let sent ← base.Planes.new baseBaseInst i1 i2
  let i3 ← w * drafts.groups
  let one ← base.Planes.new baseBaseInst 1#usize i3
  let (self1, drafts1, sent1) ←
    supply.Streams.read_loop0 baseBaseInst
      { start := 0#usize, «end» := terms.n } self terms.n terms.f terms.slots
      terms.base terms.numbers me w drafts drafts.groups sent one
  ok ((sent1, drafts1), self1)

/-- [large_engine::supply::list]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.list_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (me : Std.Usize) (w : Std.Usize)
  (word : base.Planes B Clause0_Word) (last : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (drafts : supply.Dealt B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Word)) (supply.Dealt B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done drafts)
  | some c =>
    let i4 ← last * w
    let i5 ← i4 + c
    let s ← base.Planes.plane baseBaseInst word i5
    let drafts1 ←
      supply.Dealt.add baseBaseInst drafts
        { n := i, f := i1, slots := i2, base := i3, numbers := a } me c s
    ok (cont (iter1, drafts1))

/-- [large_engine::supply::list]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.list_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (me : Std.Usize) (drafts : supply.Dealt B Clause0_Word) (w : Std.Usize)
  (word : base.Planes B Clause0_Word) (last : Std.Usize) :
  Result (supply.Dealt B Clause0_Word)
  := do
  loop
    (fun (iter1, drafts1) => supply.list_loop0.body baseBaseInst i i1 i2 i3 a
      me w word last iter1 drafts1)
    (iter, drafts)

/-- [large_engine::supply::list]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.list_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (w : Std.Usize) (k : supply.Kind)
  (i6 : Std.Usize) (i7 : Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : text.Text)
  (word : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (base.Planes B Clause0_Word)) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i8 ← k1 / w
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 i8
    let i10 ← k1 % w
    let i11 ← i9 >>> i10
    let i12 ← lift (i11 &&& 1#u8)
    if i12 = 1#u8
    then
      let i13 ← k1 / w
      let i14 ← i7 + i13
      let j ←
        supply.Frame.holder
          { kind := k, start := i6, free := i7, extra := v1, left := v2 }
          { n := i, f := i1, slots := i2, base := i3, numbers := a } i14
      let (plane, plane_mut_back) ← base.Planes.plane_mut baseBaseInst word k1
      let i15 ← j * w
      let i16 ← k1 % w
      let i17 ← i15 + i16
      let s ←
        base.Planes.plane baseBaseInst { planes := i4, count := i5, data := v }
          i17
      let i18 ← baseBaseInst.neg 1#u64
      let plane1 ← baseBaseInst.add_scaled plane s i18
      let minus ← base.Planes.new baseBaseInst 1#usize i5
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut minus.data)
      let i19 ← baseBaseInst.neg 1#u64
      let s2 ← baseBaseInst.add_scaled s1 plane1 i19
      let v3 := deref_mut_back s2
      let r ← baseBaseInst.RING
      let i20 ← base.Ring.bits r
      let out1 ←
        text.Text.put_all baseBaseInst out { minus with data := v3 } i20
      let word1 := plane_mut_back plane1
      ok (cont (iter1, out1, word1))
    else ok (cont (iter1, out, word))

/-- [large_engine::supply::list]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.list_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (out : text.Text) (i4 : Std.Usize) (i5 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (w : Std.Usize) (k : supply.Kind)
  (i6 : Std.Usize) (i7 : Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec Std.U8)
  (word : base.Planes B Clause0_Word) :
  Result text.Text
  := do
  loop
    (fun (iter1, out1, word1) => supply.list_loop1.body baseBaseInst i i1 i2 i3
      a i4 i5 v w k i6 i7 v1 v2 iter1 out1 word1)
    (iter, out, word)

/-- [large_engine::supply::list]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.list
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (me : Std.Usize)
  (p : ((base.Planes B Clause0_Word) × (supply.Dealt B Clause0_Word)))
  (p1 : (supply.Kind × (Option (base.Planes B Clause0_Word))))
  (out : text.Text) (without : Std.U64) :
  Result (((base.Planes B Clause0_Word) × (base.Planes B Clause0_Word)) ×
    text.Text)
  := do
  let (kind, values) := p1
  let (sent, drafts) := p
  let b ← supply.Dealt.deals baseBaseInst drafts terms me
  if b
  then
    let r ← baseBaseInst.RING
    let w ← base.Ring.planes r
    let i ← me + 1#usize
    let i1 ← i % terms.n
    let fit ← supply.Fit.new baseBaseInst terms kind i1
    let (word, unknowns) ←
      supply.Fit.complete baseBaseInst fit terms (some sent) values sent.count
    let i2 := alloc.vec.Vec.len fit.frame.left
    let last ← i2 - 1#usize
    let drafts1 ←
      supply.list_loop0 baseBaseInst { start := 0#usize, «end» := w } 
        terms.n terms.f terms.slots terms.base terms.numbers me drafts w word
        last
    let i3 ← last * w
    let out1 ←
      supply.list_loop1 baseBaseInst { start := 0#usize, «end» := i3 } 
        terms.n terms.f terms.slots terms.base terms.numbers out sent.planes
        sent.count sent.data w fit.frame.kind fit.frame.start fit.frame.free
        fit.frame.extra fit.frame.left word
    let p2 ← supply.Dealt.mix baseBaseInst drafts1 terms without
    ok ((p2, unknowns), out1)
  else
    let r ← baseBaseInst.RING
    let i ← points.Terms.values terms r
    let none1 ← base.Planes.new baseBaseInst i sent.count
    let p2 ← supply.Dealt.mix baseBaseInst drafts terms without
    ok ((p2, none1), out)

/-- [large_engine::supply::all_weights]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.all_weights_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some j =>
    let a1 ←
      points.Terms.point baseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } j
    let nodes1 ← alloc.vec.Vec.push nodes a1
    ok (cont (iter1, nodes1))

/-- [large_engine::supply::all_weights]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.all_weights_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, nodes1) => supply.all_weights_loop0.body baseBaseInst i i1 i2
      i3 a iter1 nodes1)
    (iter, nodes)

/-- [large_engine::supply::all_weights]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.all_weights_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let a1 ←
      points.Terms.slot baseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } s
    let slots1 ← alloc.vec.Vec.push slots a1
    ok (cont (iter1, slots1))

/-- [large_engine::supply::all_weights]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.all_weights_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, slots1) => supply.all_weights_loop1.body baseBaseInst i i1 i2
      i3 a iter1 slots1)
    (iter, slots)

/-- [large_engine::supply::all_weights]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.all_weights
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let nodes ←
    supply.all_weights_loop0 baseBaseInst
      { start := 0#usize, «end» := terms.n } terms.n terms.f terms.slots
      terms.base terms.numbers (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let slots ←
    supply.all_weights_loop1 baseBaseInst
      { start := 0#usize, «end» := terms.slots } terms.n terms.f terms.slots
      terms.base terms.numbers (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let s := alloc.vec.Vec.deref nodes
  let s1 := alloc.vec.Vec.deref slots
  points.lagrange baseBaseInst s s1

/-- [large_engine::supply::spread]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.spread_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : base.Planes B Clause0_Word) (runs : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) («to» : base.Planes B Clause0_Word)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × Std.Usize) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let (i1, _) ← Slice.index_usize runs i
    let (_, i2) ← Slice.index_usize runs i
    let p ← base.Planes.part baseBaseInst x «at» i2
    let to1 ← base.Planes.add_at baseBaseInst «to» i1 p
    let (_, i3) ← Slice.index_usize runs i
    let at1 ← «at» + i3
    ok (cont (iter1, to1, at1))

/-- [large_engine::supply::spread]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.spread_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («to» : base.Planes B Clause0_Word)
  (x : base.Planes B Clause0_Word) (runs : Slice (Std.Usize × Std.Usize))
  («at» : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, to1, at1) => supply.spread_loop.body baseBaseInst x runs iter1
      to1 at1)
    (iter, «to», «at»)

/-- [large_engine::supply::spread]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.spread
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : base.Planes B Clause0_Word) (x : base.Planes B Clause0_Word)
  (runs : Slice (Std.Usize × Std.Usize)) :
  Result (base.Planes B Clause0_Word)
  := do
  let i := Slice.len runs
  supply.spread_loop baseBaseInst { start := 0#usize, «end» := i } «to» x runs
    0#usize

/-- [large_engine::supply::choose]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.choose_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize)
  (runs : Slice ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  (w : Std.Usize) (bits : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (streams : supply.Streams)
  (sent : base.Planes B Clause0_Word) (got : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Streams ×
    (base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
    (supply.Streams × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, sent, got))
  | some c =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Stream) streams.to l
    let i ← l * w
    let i1 ← i + c
    let (s1, plane_mut_back) ← base.Planes.plane_mut baseBaseInst sent i1
    let (_, i2) ← Slice.index_usize runs me
    let (s2, s3) ← baseBaseInst.draw s s1 i2 bits
    let (s4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Stream) streams.from l
    let (s5, plane_mut_back1) ← base.Planes.plane_mut baseBaseInst got c
    let (_, i3) ← Slice.index_usize runs l
    let (s6, s7) ← baseBaseInst.draw s4 s5 i3 bits
    let got1 := plane_mut_back1 s7
    let v := index_mut_back1 s6
    let sent1 := plane_mut_back s3
    let v1 := index_mut_back s2
    ok (cont (iter1, { streams with «to» := v1, «from» := v }, sent1, got1))

/-- [large_engine::supply::choose]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.choose_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (streams : supply.Streams)
  (runs : Slice ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  (w : Std.Usize) (bits : Std.Usize) (sent : base.Planes B Clause0_Word)
  (l : Std.Usize) (got : base.Planes B Clause0_Word) :
  Result (supply.Streams × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word))
  := do
  loop
    (fun (iter1, streams1, sent1, got1) => supply.choose_loop0_loop0.body
      baseBaseInst me runs w bits l iter1 streams1 sent1 got1)
    (iter, streams, sent, got)

/-- [large_engine::supply::choose]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.choose_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize)
  (runs : Slice ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  (w : Std.Usize) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (streams : supply.Streams) (drafts : base.Planes B Clause0_Word)
  (sent : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Streams ×
    (base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
    (supply.Streams × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, drafts, sent))
  | some l =>
    let (_, i) ← Slice.index_usize runs l
    let got ← base.Planes.new baseBaseInst w i
    let i1 ← if l = me
             then ok 0#usize
             else ok w
    let (streams1, sent1, got1) ←
      supply.choose_loop0_loop0 baseBaseInst { start := 0#usize, «end» := i1 }
        me streams runs w bits sent l got
    let (v, _) ← Slice.index_usize runs l
    let s := alloc.vec.Vec.deref v
    let drafts1 ← supply.spread baseBaseInst drafts got1 s
    ok (cont (iter1, streams1, drafts1, sent1))

/-- [large_engine::supply::choose]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.choose_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (streams : supply.Streams)
  (runs : Slice ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  (w : Std.Usize) (bits : Std.Usize) (drafts : base.Planes B Clause0_Word)
  (sent : base.Planes B Clause0_Word) :
  Result (supply.Streams × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word))
  := do
  loop
    (fun (iter1, streams1, drafts1, sent1) => supply.choose_loop0.body
      baseBaseInst me runs w bits iter1 streams1 drafts1 sent1)
    (iter, streams, drafts, sent)

/-- [large_engine::supply::choose]: loop body 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.choose_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word)
  (runs : Slice ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (own : base.Planes B Clause0_Word)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × Std.Usize) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some i2 =>
    let (v1, _) ← Slice.index_usize runs me
    let (i3, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v1 i2
    let (v2, _) ← Slice.index_usize runs me
    let (_, i4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v2 i2
    let p ←
      base.Planes.part baseBaseInst { planes := i, count := i1, data := v } i3
        i4
    let own1 ← base.Planes.add_at baseBaseInst own «at» p
    let (v3, _) ← Slice.index_usize runs me
    let (_, i5) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v3 i2
    let at1 ← «at» + i5
    ok (cont (iter1, own1, at1))

/-- [large_engine::supply::choose]: loop 2:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.choose_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (runs : Slice ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  (own : base.Planes B Clause0_Word) («at» : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, own1, at1) => supply.choose_loop1.body baseBaseInst me i i1 v
      runs iter1 own1 at1)
    (iter, own, «at»)

/-- [large_engine::supply::choose]: loop body 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.choose_loop2.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (w : Std.Usize) (bits : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (fit : supply.Fit) (i6 : Std.Usize) (i7 : Std.Usize)
  (v1 : alloc.vec.Vec Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (out : text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i8 ← k / w
    let i9 ← i1 + i8
    let i10 ←
      supply.Frame.holder fit.frame
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i9
    let i11 ← i10 * w
    let i12 ← k % w
    let i13 ← i11 + i12
    let gap ←
      base.Planes.rows baseBaseInst { planes := i4, count := i5, data := v }
        i13 1#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut gap.data)
    let s1 ←
      base.Planes.plane baseBaseInst { planes := i6, count := i7, data := v1 }
        k
    let i14 ← baseBaseInst.neg 1#u64
    let s2 ← baseBaseInst.add_scaled s s1 i14
    let v2 := deref_mut_back s2
    let out1 ← text.Text.put_all baseBaseInst out { gap with data := v2 } bits
    ok (cont (iter1, out1))

/-- [large_engine::supply::choose]: loop 3:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.choose_loop2
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : text.Text) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (w : Std.Usize) (bits : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (fit : supply.Fit) (i6 : Std.Usize) (i7 : Std.Usize)
  (v1 : alloc.vec.Vec Clause0_Word) :
  Result text.Text
  := do
  loop
    (fun (iter1, out1) => supply.choose_loop2.body baseBaseInst i i1 i2 i3 a w
      bits i4 i5 v fit i6 i7 v1 iter1 out1)
    (iter, out)

/-- [large_engine::supply::choose]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.choose
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (p : (points.Terms × Std.Usize)) (streams : supply.Streams)
  (p1 : (program.Shape × (Slice ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
  Std.Usize)))) (values : base.Planes B Clause0_Word) (out : text.Text) :
  Result ((base.Planes B Clause0_Word) × supply.Streams × text.Text)
  := do
  let (terms, me) := p
  let (shape, runs) := p1
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let r1 ← baseBaseInst.RING
  let bits ← base.Ring.bits r1
  let r2 ← baseBaseInst.RING
  let i ← base.Ring.planes r2
  let drafts ← base.Planes.new baseBaseInst i values.count
  let i1 ← terms.n * w
  let (_, i2) ← Slice.index_usize runs me
  let sent ← base.Planes.new baseBaseInst i1 i2
  let (_, i3) ← Slice.index_usize runs me
  let own ← base.Planes.new baseBaseInst values.planes i3
  let (streams1, drafts1, sent1) ←
    supply.choose_loop0 baseBaseInst { start := 0#usize, «end» := terms.n } me
      streams runs w bits drafts sent
  if sent1.count > 0#usize
  then
    let i4 ← me + 1#usize
    let i5 ← i4 % terms.n
    let fit ← supply.Fit.new baseBaseInst terms (supply.Kind.Aimed shape) i5
    let (v, _) ← Slice.index_usize runs me
    let i6 := alloc.vec.Vec.len v
    let own1 ←
      supply.choose_loop1 baseBaseInst { start := 0#usize, «end» := i6 } me
        values.planes values.count values.data runs own 0#usize
    let (word, _) ←
      supply.Fit.complete baseBaseInst fit terms (some sent1) (some own1)
        sent1.count
    let i7 ← word.planes - w
    let p2 ← base.Planes.rows baseBaseInst word i7 w
    let (v1, _) ← Slice.index_usize runs me
    let s := alloc.vec.Vec.deref v1
    let drafts2 ← supply.spread baseBaseInst drafts1 p2 s
    let i8 ← word.planes - w
    let out1 ←
      supply.choose_loop2 baseBaseInst { start := 0#usize, «end» := i8 } out
        terms.n terms.f terms.slots terms.base terms.numbers w bits
        sent1.planes sent1.count sent1.data fit word.planes word.count
        word.data
    ok (drafts2, streams1, out1)
  else ok (drafts1, streams1, out)

/-- [large_engine::supply::chosen]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.chosen_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (p : Std.Usize) (i2 : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (text1 : text.Text)
  (all : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (base.Planes B Clause0_Word) × (core.result.Result Unit seed_engine.Abort))
    (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (text1, all, good))
  | some k =>
    let i3 ← p + 1#usize
    let i4 ← i3 + i1
    let i5 ← k / w
    let i6 ← i4 + i5
    let j ← i6 % i
    let b ← core.result.Result.is_ok good
    if b
    then
      let i7 ← j * w
      let i8 ← k % w
      let i9 ← i7 + i8
      let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst all i9
      let r ← baseBaseInst.RING
      let i10 ← base.Ring.bits r
      let (good1, text2, s1) ←
        text.Text.take baseBaseInst text1 s 0#usize i2 i10
      let all1 := plane_mut_back s1
      ok (cont (iter1, text2, all1, good1))
    else ok (cont (iter1, text1, all, good))

/-- [large_engine::supply::chosen]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.chosen_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (p : Std.Usize) (text1 : text.Text) (i2 : Std.Usize) (w : Std.Usize)
  (all : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, text2, all1, good1) => supply.chosen_loop.body baseBaseInst i
      i1 p i2 w iter1 text2 all1 good1)
    (iter, text1, all, good)

/-- [large_engine::supply::chosen]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.chosen
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms)
  (p : (Std.Usize × ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize)))
  (text1 : text.Text) («to» : base.Planes B Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text ×
    (base.Planes B Clause0_Word))
  := do
  let (p1, runs) := p
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let (v, i) := runs
  let all ← base.Planes.new baseBaseInst «to».planes i
  let i1 ← terms.n - terms.f
  let i2 ← i1 - 1#usize
  let i3 ← i2 * w
  let (text2, all1, good) ←
    supply.chosen_loop baseBaseInst { start := 0#usize, «end» := i3 } 
      terms.n terms.f p1 text1 i w all (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch good
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref v
    let to1 ← supply.spread baseBaseInst «to» all1 s
    ok (core.result.Result.Ok (), text2, to1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, text2, «to»)

/-- [large_engine::supply::chosen_columns]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.chosen_columns_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U64) (columns : Slice Std.Usize) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some i3 =>
    let i4 ← i3 / i2
    let s ← base.Matrix.row { rows := i, cols := i1, «at» := v, high := v1 } i4
    let i5 ← i3 % i2
    let i6 ← Slice.index_usize columns i5
    let i7 ← Slice.index_usize s i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v2 i3
    let v3 := index_mut_back i7
    ok (cont (iter1, v3))

/-- [large_engine::supply::chosen_columns]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.chosen_columns_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (columns : Slice Std.Usize) (i2 : Std.Usize) (v2 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v3) => supply.chosen_columns_loop.body i i1 v v1 columns i2
      iter1 v3)
    (iter, v2)

/-- [large_engine::supply::chosen_columns]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.chosen_columns
  (read : base.Matrix) (columns : Slice Std.Usize) : Result base.Matrix := do
  let i := Slice.len columns
  let out ← base.Matrix.new read.rows i
  let i1 := alloc.vec.Vec.len out.at
  let v ←
    supply.chosen_columns_loop { start := 0#usize, «end» := i1 } read.rows
      read.cols read.at read.high columns out.cols out.at
  ok { out with «at» := v }

/-- [large_engine::supply::pieces]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.pieces_loop0.body
  (i : Std.Usize) (idle : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (turns : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turns)
  | some t =>
    let i1 ← idle * t
    let i2 ← i1 / i
    let i3 ← i2 * turns
    let i4 ← idle * turns
    let i5 ← i4 / i
    let i6 ← i5 * t
    if i3 > i6
    then ok (cont (iter1, t))
    else ok (cont (iter1, turns))

/-- [large_engine::supply::pieces]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (idle : Std.Usize)
  (turns : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, turns1) => supply.pieces_loop0.body i idle iter1 turns1)
    (iter, turns)

/-- [large_engine::supply::pieces]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.pieces_loop1.body
  (i : Std.Usize) (count : Std.Usize) (shift : Std.Usize) (turns : Std.Usize)
  (parts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize
    × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i1 ← count * k
    let «from» ← i1 / parts
    let i2 ← k + 1#usize
    let i3 ← count * i2
    let «to» ← i3 / parts
    let i4 ← «to» - «from»
    let i5 ← k * turns
    let i6 ← i5 / parts
    let i7 ← i6 + shift
    let i8 ← i7 % turns
    let i9 ← i * i8
    let i10 ← i9 / turns
    let out1 ← alloc.vec.Vec.push out («from», i4, i10)
    ok (cont (iter1, out1))

/-- [large_engine::supply::pieces]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.pieces_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (count : Std.Usize)
  (shift : Std.Usize) (turns : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) (parts : Std.Usize)
  :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => supply.pieces_loop1.body i count shift turns parts
      iter1 out1)
    (iter, out)

/-- [large_engine::supply::pieces]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.pieces
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (kind : supply.Kind) (count : Std.Usize)
  (shift : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  let s ← lift (Array.to_slice (Std.Array.empty (Array Std.U64 8#usize)))
  let v ← supply.Kind.unknowns baseBaseInst kind terms s
  let i := alloc.vec.Vec.len v
  let r ← baseBaseInst.RING
  let i1 ← base.Ring.planes r
  let i2 ← i / i1
  let idle ← terms.f + i2
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize terms.n 16#usize
  let i4 ← i3 + 1#usize
  let turns ←
    supply.pieces_loop0 { start := 2#usize, «end» := i4 } terms.n idle 1#usize
  let i5 ← count / 32#usize
  let parts ← core.cmp.impls.OrdUsize.clamp i5 1#usize turns
  supply.pieces_loop1 { start := 0#usize, «end» := parts } terms.n count shift
    turns (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.Usize)) parts

/-- [large_engine::supply::lanes]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.lanes
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : Option (base.Planes B Clause0_Word)) («from» : Std.Usize)
  (len : Std.Usize) :
  Result (Option (base.Planes B Clause0_Word))
  := do
  match x with
  | none => ok none
  | some x1 => let p ← base.Planes.part baseBaseInst x1 «from» len
               ok (some p)

/-- [large_engine::supply::hand]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.hand_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (kind : supply.Kind)
  (corrections : Option (base.Planes B Clause0_Word))
  (values : Option (base.Planes B Clause0_Word))
  (all : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (base.Ring × supply.Fit)) (out : Slice text.Text)
  (shifts : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (base.Ring × supply.Fit)) × (Slice text.Text) × (base.Planes B
    Clause0_Word)) ((alloc.vec.Vec (base.Ring × supply.Fit)) × (Slice
    text.Text) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out, shifts))
  | some k =>
    let («from», len, start) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) all k
    let («at», fits) ← supply.Fits.of baseBaseInst v terms kind start
    let x ← supply.lanes baseBaseInst corrections «from» len
    let y ← supply.lanes baseBaseInst values «from» len
    let (_, f) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
        supply.Fit)) fits «at»
    let o1 ← core.option.Option.as_ref x
    let o2 ← core.option.Option.as_ref y
    let (p, out1) ← supply.Fit.slices baseBaseInst f terms o1 o2 len out
    let shifts1 ← base.Planes.add_at baseBaseInst shifts «from» p
    ok (cont (iter1, fits, out1, shifts1))

/-- [large_engine::supply::hand]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.hand_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (terms : points.Terms)
  (v : alloc.vec.Vec (base.Ring × supply.Fit)) (kind : supply.Kind)
  (out : Slice text.Text) (corrections : Option (base.Planes B Clause0_Word))
  (values : Option (base.Planes B Clause0_Word))
  (all : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (shifts : base.Planes B Clause0_Word) :
  Result ((alloc.vec.Vec (base.Ring × supply.Fit)) × (Slice text.Text) ×
    (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, v1, out1, shifts1) => supply.hand_loop.body baseBaseInst terms
      kind corrections values all iter1 v1 out1 shifts1)
    (iter, v, out, shifts)

/-- [large_engine::supply::hand]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.hand
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (fits : supply.Fits)
  (t : (supply.Kind × Std.Usize × Std.Usize))
  (p : ((Option (base.Planes B Clause0_Word)) × (Option (base.Planes B
  Clause0_Word)))) (out : Slice text.Text) :
  Result ((base.Planes B Clause0_Word) × supply.Fits × (Slice text.Text))
  := do
  let (corrections, values) := p
  let (kind, count, shift) := t
  let all ← supply.pieces baseBaseInst terms kind count shift
  let (_, _, i) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.Usize × Std.Usize)) all 0#usize
  let (first, fits1) ← supply.Fits.of baseBaseInst fits terms kind i
  let (_, f) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
      supply.Fit)) fits1 first
  let shifts ← base.Planes.new baseBaseInst f.solve.rows count
  let i1 := alloc.vec.Vec.len all
  let (v, out1, shifts1) ←
    supply.hand_loop baseBaseInst { start := 0#usize, «end» := i1 } terms fits1
      kind out corrections values all shifts
  match kind with
  | supply.Kind.Wire _ =>
    let v1 ← alloc.vec.Vec.clear Global v
    ok (shifts1, v1, out1)
  | supply.Kind.Aimed _ => ok (shifts1, v, out1)
  | supply.Kind.Zero _ => ok (shifts1, v, out1)
  | supply.Kind.Gate => ok (shifts1, v, out1)

/-- [large_engine::supply::{impl core::default::Default for large_engine::supply::Turns}::default]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Turns.Insts.CoreDefaultDefault.default : Result supply.Turns := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (Bool × supply.Frame)
  ok v

/-- Trait implementation: [large_engine::supply::{impl core::default::Default for large_engine::supply::Turns}]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Turns.Insts.CoreDefaultDefault : core.default.Default supply.Turns
  := {
  default := supply.Turns.Insts.CoreDefaultDefault.default
}

/-- [large_engine::supply::{large_engine::supply::Turns}::holds]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Turns.holds
  (self : supply.Turns) («at» : Std.Usize) (prime : Bool) (kind : supply.Kind)
  (start : Std.Usize) :
  Result Bool
  := do
  let (b, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool ×
      supply.Frame)) self «at»
  if b = prime
  then
    let (_, f) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool ×
        supply.Frame)) self «at»
    let b1 ← supply.Kind.Insts.CoreCmpPartialEqKind.eq f.kind kind
    if b1
    then
      let (_, f1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool ×
          supply.Frame)) self «at»
      ok (f1.start = start)
    else ok false
  else ok false

/-- [large_engine::supply::{large_engine::supply::Turns}::of]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Turns.of_loop.body
  (kind : supply.Kind) (start : Std.Usize) (prime : Bool) (self : supply.Turns)
  («at» : Std.Usize) :
  Result (ControlFlow (supply.Turns × Std.Usize) ((alloc.vec.Vec (Bool ×
    supply.Frame)) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self
  if «at» < i
  then
    let b ← supply.Turns.holds self «at» prime kind start
    if b
    then ok (done (self, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self, «at»))

/-- [large_engine::supply::{large_engine::supply::Turns}::of]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Turns.of_loop
  (self : supply.Turns) (kind : supply.Kind) (start : Std.Usize) (prime : Bool)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Bool × supply.Frame)) × Std.Usize)
  := do
  loop
    (fun (self1, at1) => supply.Turns.of_loop.body kind start prime self1 at1)
    (self, «at»)

/-- [large_engine::supply::{large_engine::supply::Turns}::of]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Turns.of
  (self : supply.Turns) (terms : points.Terms) (ring : base.Ring)
  (kind : supply.Kind) (start : Std.Usize) :
  Result (Std.Usize × supply.Turns)
  := do
  let prime ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Q
  let (v, «at») ← supply.Turns.of_loop self kind start prime 0#usize
  let i := alloc.vec.Vec.len v
  if «at» = i
  then
    let f ← supply.Frame.new terms ring kind start
    let v1 ← alloc.vec.Vec.push v (prime, f)
    ok («at», v1)
  else ok («at», v)

/-- [large_engine::supply::{large_engine::supply::Turns}::take]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Turns.take_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize) (kind : supply.Kind) (terms : points.Terms)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : supply.Turns)
  (text1 : text.Text) (x : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Turns ×
    text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort)) ((core.result.Result Unit seed_engine.Abort) ×
    supply.Turns × text.Text × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, self, text1, x))
  | some k =>
    let b ← core.result.Result.is_ok good
    if b
    then
      let (_, _, i) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × Std.Usize)) all k
      let r ← baseBaseInst.RING
      let («at», self1) ← supply.Turns.of self terms r kind i
      let (_, f) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool ×
          supply.Frame)) self1 «at»
      let (i1, _, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × Std.Usize)) all k
      let (_, i2, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × Std.Usize)) all k
      let (good1, text2, x1) ←
        supply.Frame.take baseBaseInst f (terms, me) (i1, i2) text1 x
      ok (cont (iter1, self1, text2, x1, good1))
    else ok (cont (iter1, self, text1, x, good))

/-- [large_engine::supply::{large_engine::supply::Turns}::take]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Turns.take_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : supply.Turns)
  (me : Std.Usize) (kind : supply.Kind) (text1 : text.Text)
  (x : base.Planes B Clause0_Word) (terms : points.Terms)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (good : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × supply.Turns ×
    text.Text × (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, self1, text2, x1, good1) => supply.Turns.take_loop.body
      baseBaseInst me kind terms all iter1 self1 text2 x1 good1)
    (iter, self, text1, x, good)

/-- [large_engine::supply::{large_engine::supply::Turns}::take]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Turns.take
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : supply.Turns) (p : (points.Terms × Std.Usize))
  (p1 : (supply.Kind × Std.Usize)) (text1 : text.Text)
  (x : base.Planes B Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × supply.Turns ×
    text.Text × (base.Planes B Clause0_Word))
  := do
  let (terms, me) := p
  let (kind, shift) := p1
  let all ← supply.pieces baseBaseInst terms kind x.count shift
  let i := alloc.vec.Vec.len all
  supply.Turns.take_loop baseBaseInst { start := 0#usize, «end» := i } self me
    kind text1 x terms all (core.result.Result.Ok ())

/-- [large_engine::supply::gather]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.gather_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) («to» : Std.Usize) («at» : Std.Usize)
  (count : Std.Usize) (part : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, plane_mut_back) ← base.Planes.plane_mut baseHeldInst.BaseInst out c
    let s1 ← base.Planes.plane baseHeldInst.BaseInst part c
    let s2 ← baseHeldInst.BaseInst.add_lanes s «to» s1 «at» count
    let out1 := plane_mut_back s2
    ok (cont (iter1, out1))

/-- [large_engine::supply::gather]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.gather_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word) («to» : Std.Usize)
  («at» : Std.Usize) (count : Std.Usize)
  (part : base.Planes B Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => supply.gather_loop.body baseHeldInst «to» «at» count
      part iter1 out1)
    (iter, out)

/-- [large_engine::supply::gather]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.gather
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (out : base.Planes B Clause0_Clause0_Word)
  («to» : Std.Usize) (part : base.Data) («at» : Std.Usize) (count : Std.Usize)
  :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let part1 ← base.seen baseHeldInst part
  supply.gather_loop baseHeldInst { start := 0#usize, «end» := out.planes } out
    «to» «at» count part1

end large_engine
