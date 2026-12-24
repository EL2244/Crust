-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.LargeEngineKeys.Funs.Check
import Rust.LargeEngineKeys.Funs.CoreSrcOption
import Rust.LargeEngineKeys.Funs.CoreSrcTuple
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.Numbers
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::program::number]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.number
  (out : alloc.vec.Vec Std.U8) (x : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U64 x)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [large_engine::program::numbers]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.numbers_loop.body
  (x : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let out1 ← program.number out i1
    ok (cont (iter1, out1))

/-- [large_engine::program::numbers]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => program.numbers_loop.body x iter1 out1)
    (iter, out)

/-- [large_engine::program::numbers]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.numbers
  (out : alloc.vec.Vec Std.U8) (x : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  program.numbers_loop { start := 0#usize, «end» := i } out x

/-- [large_engine::program::{large_engine::program::Step}::put]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Step.put_loop.body
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let s ← lift (Array.to_slice (Array.make 2#usize [ w, w1 ]))
    let out1 ← program.numbers out s
    ok (cont (iter1, out1))

/-- [large_engine::program::{large_engine::program::Step}::put]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Step.put_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => program.Step.put_loop.body v iter1 out1)
    (iter, out)

/-- [large_engine::program::{large_engine::program::Step}::put]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Step.put
  (self : program.Step) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ←
    match self.kind with
    | program.Kind.Gate _ =>
      do
      let a := Array.repeat 2#usize 0#usize
      let s ← lift (Array.to_slice a)
      program.numbers out s
    | program.Kind.Lift m _ formed _ _ _ =>
      do
      let i ← lift (UScalar.cast_fromBool .Usize formed)
      let i1 ← 1#usize + i
      let s ← lift (Array.to_slice (Array.make 2#usize [ i1, m ]))
      program.numbers out s
    | program.Kind.Values t _ =>
      match t with
      | program.To.Rows =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, 0#usize ]))
        program.numbers out s
      | program.To.Plain =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, 1#usize ]))
        program.numbers out s
      | program.To.Slots =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, 2#usize ]))
        program.numbers out s
      | program.To.Equal =>
        do
        let a := Array.repeat 2#usize 3#usize
        let s ← lift (Array.to_slice a)
        program.numbers out s
      | program.To.Same _ =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, 4#usize ]))
        program.numbers out s
      | program.To.Load =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, 5#usize ]))
        program.numbers out s
      | program.To.Packed =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, 6#usize ]))
        program.numbers out s
      | program.To.Coordinates per =>
        do
        let i ← 8#usize + per
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, i ]))
        program.numbers out s
      | program.To.Level =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, 7#usize ]))
        program.numbers out s
  let i := alloc.vec.Vec.len self.form.products
  let out2 ← program.number out1 i
  let i1 := alloc.vec.Vec.len self.form.products
  let out3 ←
    program.Step.put_loop { start := 0#usize, «end» := i1 } self.form.products
      out2
  match self.form.linear with
  | none =>
    let out4 ← program.number out3 0#usize
    match self.form.star with
    | none => program.number out4 0#usize
    | some star =>
      let i2 := star.x
      let i3 := star.s
      let s ←
        lift (Array.to_slice
          (Array.make 4#usize [ star.period, star.runs, i2, i3 ]))
      program.numbers out4 s
  | some w =>
    let i2 ← w + 1#usize
    let out4 ← program.number out3 i2
    match self.form.star with
    | none => program.number out4 0#usize
    | some star =>
      let i3 := star.x
      let i4 := star.s
      let s ←
        lift (Array.to_slice
          (Array.make 4#usize [ star.period, star.runs, i3, i4 ]))
      program.numbers out4 s

/-- [large_engine::program::{large_engine::program::Shape}::number]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Shape.number (self : program.Shape) : Result Std.Usize := do
  match self with
  | program.Shape.Lanes => ok 0#usize
  | program.Shape.Whole => ok 1#usize
  | program.Shape.Equal => ok 2#usize
  | program.Shape.Plain => ok 300#usize
  | program.Shape.Level => ok 301#usize
  | program.Shape.Low k => 7#usize + k
  | program.Shape.OneLanes => ok 3#usize
  | program.Shape.OneWhole => ok 4#usize
  | program.Shape.OnePlain => ok 5#usize
  | program.Shape.OneTrace => ok 6#usize

/-- [large_engine::program::{large_engine::program::Node}::put]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Node.put_loop0.body
  (parts : alloc.vec.Vec (program.Wire × Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U64)) parts i
    let out1 ← program.number out w
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U64)) parts i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    ok (cont (iter1, out2))

/-- [large_engine::program::{large_engine::program::Node}::put]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Node.put_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (parts : alloc.vec.Vec (program.Wire × Std.U64)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => program.Node.put_loop0.body parts iter1 out1)
    (iter, out)

/-- [large_engine::program::{large_engine::program::Node}::put]: loop body 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Node.put_loop1.body
  (parts : alloc.vec.Vec program.Wire) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        parts i
    let out1 ← program.number out w
    ok (cont (iter1, out1))

/-- [large_engine::program::{large_engine::program::Node}::put]: loop 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Node.put_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (parts : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => program.Node.put_loop1.body parts iter1 out1)
    (iter, out)

/-- [large_engine::program::{large_engine::program::Node}::put]: loop body 2:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Node.put_loop2.body
  (lanes : alloc.vec.Vec (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) lanes i
    let i2 ← 2#usize * i1
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) lanes i
    let i3 ← lift (UScalar.cast_fromBool .Usize b)
    let i4 ← i2 + i3
    let out1 ← program.number out i4
    ok (cont (iter1, out1))

/-- [large_engine::program::{large_engine::program::Node}::put]: loop 2:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Node.put_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => program.Node.put_loop2.body lanes iter1 out1)
    (iter, out)

/-- [large_engine::program::{large_engine::program::Node}::put]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Node.put
  (self : program.Node) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := read_discriminant self.ring
  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 ← program.Shape.number self.shape
  let s ← lift (Array.to_slice (Array.make 3#usize [ i1, self.count, i2 ]))
  let out1 ← program.numbers out s
  match self.op with
  | program.Op.Drawn words =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, words.pool ]))
    program.numbers out1 s1
  | program.Op.Given => program.number out1 1#usize
  | program.Op.Chosen run1 =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 2#usize, run1 ]))
    program.numbers out1 s1
  | program.Op.Kept step =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 3#usize, step ]))
    program.numbers out1 s1
  | program.Op.Root step =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 4#usize, step ]))
    program.numbers out1 s1
  | program.Op.Iota step =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 5#usize, step ]))
    program.numbers out1 s1
  | program.Op.Sum parts constant =>
    let i3 := alloc.vec.Vec.len parts
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 8#usize, i3 ]))
    let out2 ← program.numbers out1 s1
    let a ← lift (core.num.U64.to_le_bytes constant)
    let s2 ← lift (Array.to_slice a)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
    let i4 := alloc.vec.Vec.len parts
    program.Node.put_loop0 { start := 0#usize, «end» := i4 } out3 parts
  | program.Op.Parity w =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 6#usize, w ]))
    program.numbers out1 s1
  | program.Op.Cast w =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 11#usize, w ]))
    program.numbers out1 s1
  | program.Op.Part w «from» =>
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ 7#usize, w, «from» ]))
    program.numbers out1 s1
  | program.Op.Join parts =>
    let i3 := alloc.vec.Vec.len parts
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 9#usize, i3 ]))
    let out2 ← program.numbers out1 s1
    let i4 := alloc.vec.Vec.len parts
    program.Node.put_loop1 { start := 0#usize, «end» := i4 } out2 parts
  | program.Op.Pick w lanes =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 10#usize, w ]))
    let out2 ← program.numbers out1 s1
    let i3 := alloc.vec.Vec.len lanes
    program.Node.put_loop2 { start := 0#usize, «end» := i3 } out2 lanes

/-- [large_engine::program::{large_engine::program::Plan}::digest]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Plan.digest_loop0.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let out1 ← program.Node.put n out
    ok (cont (iter1, out1))

/-- [large_engine::program::{large_engine::program::Plan}::digest]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Plan.digest_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => program.Plan.digest_loop0.body v iter1 out1)
    (iter, out)

/-- [large_engine::program::{large_engine::program::Plan}::digest]: loop body 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Plan.digest_loop1.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let out1 ← program.Step.put s out
    ok (cont (iter1, out1))

/-- [large_engine::program::{large_engine::program::Plan}::digest]: loop 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Plan.digest_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => program.Plan.digest_loop1.body v iter1 out1)
    (iter, out)

/-- [large_engine::program::{large_engine::program::Plan}::digest]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.digest
  (self : program.Plan) : Result (Array Std.U8 64#usize) := do
  let out ← points.Terms.encode self.terms
  let i ← lift (UScalar.cast_fromBool .Usize self.groups)
  let i1 ← lift (UScalar.cast_fromBool .Usize self.values)
  let i2 ← 2#usize * i1
  let i3 ← i + i2
  let i4 := alloc.vec.Vec.len self.nodes
  let s ← lift (Array.to_slice (Array.make 2#usize [ i3, i4 ]))
  let out1 ← program.numbers out s
  let i5 := alloc.vec.Vec.len self.nodes
  let out2 ←
    program.Plan.digest_loop0 { start := 0#usize, «end» := i5 } self.nodes out1
  let i6 := alloc.vec.Vec.len self.steps
  let out3 ←
    program.Plan.digest_loop1 { start := 0#usize, «end» := i6 } self.steps out2
  let s1 := alloc.vec.Vec.deref out3
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  seed_engine.hash.digest (Rust.toStr "large-engine/plan") s2

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Wire}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Wire.Insts.CoreCloneClone.clone
  (self : program.Wire) : Result program.Wire := do
  ok self

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Wire}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Wire.Insts.CoreCloneClone : core.clone.Clone program.Wire := {
  clone := program.Wire.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::Copy for large_engine::program::Wire}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Wire.Insts.CoreMarkerCopy : core.marker.Copy program.Wire := {
  cloneInst := program.Wire.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Wire}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Wire.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Wire := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Wire> for large_engine::program::Wire}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Wire.Insts.CoreCmpPartialEqWire.eq
  (self : program.Wire) (other : program.Wire) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Wire> for large_engine::program::Wire}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Wire.Insts.CoreCmpPartialEqWire : core.cmp.PartialEq
  program.Wire program.Wire := {
  eq := program.Wire.Insts.CoreCmpPartialEqWire.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Wire.Insts.CoreCmpPartialEqWire
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Wire}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Wire.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Wire) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Wire}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Wire.Insts.CoreCmpEq : core.cmp.Eq program.Wire := {
  partialEqInst := program.Wire.Insts.CoreCmpPartialEqWire
  assert_fields_are_eq := program.Wire.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Shape}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Shape.Insts.CoreCloneClone.clone
  (self : program.Shape) : Result program.Shape := do
  ok self

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Shape}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Shape.Insts.CoreCloneClone : core.clone.Clone program.Shape := {
  clone := program.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::Copy for large_engine::program::Shape}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Shape.Insts.CoreMarkerCopy : core.marker.Copy program.Shape := {
  cloneInst := program.Shape.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Shape}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Shape := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Shape> for large_engine::program::Shape}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : program.Shape) (other : program.Shape) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Shape.Lanes => ok true
    | program.Shape.Whole => ok true
    | program.Shape.Equal => ok true
    | program.Shape.Plain => ok true
    | program.Shape.Level => ok true
    | program.Shape.Low __self_0 =>
      match other with
      | program.Shape.Lanes => ok true
      | program.Shape.Whole => ok true
      | program.Shape.Equal => ok true
      | program.Shape.Plain => ok true
      | program.Shape.Level => ok true
      | program.Shape.Low __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Shape.OneLanes => ok true
      | program.Shape.OneWhole => ok true
      | program.Shape.OnePlain => ok true
      | program.Shape.OneTrace => ok true
    | program.Shape.OneLanes => ok true
    | program.Shape.OneWhole => ok true
    | program.Shape.OnePlain => ok true
    | program.Shape.OneTrace => ok true
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Shape> for large_engine::program::Shape}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  program.Shape program.Shape := {
  eq := program.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Shape.Insts.CoreCmpPartialEqShape
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Shape}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Shape}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Shape.Insts.CoreCmpEq : core.cmp.Eq program.Shape := {
  partialEqInst := program.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq := program.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{large_engine::program::Shape}::single]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Shape.single (self : program.Shape) : Result Bool := do
  match self with
  | program.Shape.Lanes => ok false
  | program.Shape.Whole => ok false
  | program.Shape.Equal => ok false
  | program.Shape.Plain => ok false
  | program.Shape.Level => ok false
  | program.Shape.Low _ => ok false
  | program.Shape.OneLanes => ok true
  | program.Shape.OneWhole => ok true
  | program.Shape.OnePlain => ok true
  | program.Shape.OneTrace => ok true

/-- [large_engine::program::{large_engine::program::Shape}::laned]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Shape.laned (self : program.Shape) : Result Bool := do
  match self with
  | program.Shape.Lanes => ok true
  | program.Shape.Whole => ok false
  | program.Shape.Equal => ok true
  | program.Shape.Plain => ok false
  | program.Shape.Level => ok false
  | program.Shape.Low _ => ok false
  | program.Shape.OneLanes => ok false
  | program.Shape.OneWhole => ok false
  | program.Shape.OnePlain => ok false
  | program.Shape.OneTrace => ok false

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Code}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Code.Insts.CoreCloneClone.clone
  (self : program.Code) : Result program.Code := do
  ok self

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Code}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Code.Insts.CoreCloneClone : core.clone.Clone program.Code := {
  clone := program.Code.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::Copy for large_engine::program::Code}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Code.Insts.CoreMarkerCopy : core.marker.Copy program.Code := {
  cloneInst := program.Code.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Code}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Code.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Code := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Code> for large_engine::program::Code}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Code.Insts.CoreCmpPartialEqCode.eq
  (self : program.Code) (other : program.Code) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Code.Source __self_0 __self_1 =>
      match other with
      | program.Code.Source __arg1_0 __arg1_1 =>
        let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq __self_0 __arg1_0
        if b
        then program.Shape.Insts.CoreCmpPartialEqShape.eq __self_1 __arg1_1
        else ok false
      | program.Code.Gate _ => fail panic
      | program.Code.Zero _ _ => fail panic
      | program.Code.Lift _ => fail panic
    | program.Code.Gate __self_0 =>
      match other with
      | program.Code.Source _ _ => fail panic
      | program.Code.Gate __arg1_0 =>
        base.Ring.Insts.CoreCmpPartialEqRing.eq __self_0 __arg1_0
      | program.Code.Zero _ _ => fail panic
      | program.Code.Lift _ => fail panic
    | program.Code.Zero __self_0 __self_1 =>
      match other with
      | program.Code.Source _ _ => fail panic
      | program.Code.Gate _ => fail panic
      | program.Code.Zero __arg1_0 __arg1_1 =>
        let b ← core.cmp.impls.PartialEqBool.eq __self_1 __arg1_1
        if b
        then base.Ring.Insts.CoreCmpPartialEqRing.eq __self_0 __arg1_0
        else ok false
      | program.Code.Lift _ => fail panic
    | program.Code.Lift __self_0 =>
      match other with
      | program.Code.Source _ _ => fail panic
      | program.Code.Gate _ => fail panic
      | program.Code.Zero _ _ => fail panic
      | program.Code.Lift __arg1_0 =>
        base.Ring.Insts.CoreCmpPartialEqRing.eq __self_0 __arg1_0
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Code> for large_engine::program::Code}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Code.Insts.CoreCmpPartialEqCode : core.cmp.PartialEq
  program.Code program.Code := {
  eq := program.Code.Insts.CoreCmpPartialEqCode.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Code.Insts.CoreCmpPartialEqCode
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Code}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Code.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Code) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Code}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Code.Insts.CoreCmpEq : core.cmp.Eq program.Code := {
  partialEqInst := program.Code.Insts.CoreCmpPartialEqCode
  assert_fields_are_eq := program.Code.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Words}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Words.Insts.CoreCloneClone.clone
  (self : program.Words) : Result program.Words := do
  ok self

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Words}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Words.Insts.CoreCloneClone : core.clone.Clone program.Words := {
  clone := program.Words.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::Copy for large_engine::program::Words}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Words.Insts.CoreMarkerCopy : core.marker.Copy program.Words := {
  cloneInst := program.Words.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Words}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Words.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Words := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Words> for large_engine::program::Words}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Words.Insts.CoreCmpPartialEqWords.eq
  (self : program.Words) (other : program.Words) : Result Bool := do
  if self.pool = other.pool
  then ok (self.at = other.at)
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Words> for large_engine::program::Words}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Words.Insts.CoreCmpPartialEqWords : core.cmp.PartialEq
  program.Words program.Words := {
  eq := program.Words.Insts.CoreCmpPartialEqWords.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Words.Insts.CoreCmpPartialEqWords
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Words}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Words.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Words) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Words}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Words.Insts.CoreCmpEq : core.cmp.Eq program.Words := {
  partialEqInst := program.Words.Insts.CoreCmpPartialEqWords
  assert_fields_are_eq := program.Words.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Op}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Op.Insts.CoreCloneClone.clone
  (self : program.Op) : Result program.Op := do
  match self with
  | program.Op.Drawn __self_0 =>
    let w ← program.Words.Insts.CoreCloneClone.clone __self_0
    ok (program.Op.Drawn w)
  | program.Op.Given => ok program.Op.Given
  | program.Op.Chosen __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (program.Op.Chosen i)
  | program.Op.Kept __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (program.Op.Kept i)
  | program.Op.Root __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (program.Op.Root i)
  | program.Op.Iota __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (program.Op.Iota i)
  | program.Op.Sum __self_0 __self_1 =>
    let v ←
      alloc.vec.CloneVec.clone (BuiltinClone (program.Wire × Std.U64)) __self_0
    let i ← lift (core.clone.impls.CloneU64.clone __self_1)
    ok (program.Op.Sum v i)
  | program.Op.Parity __self_0 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    ok (program.Op.Parity w)
  | program.Op.Cast __self_0 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    ok (program.Op.Cast w)
  | program.Op.Part __self_0 __self_1 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    let i ← lift (core.clone.impls.CloneUsize.clone __self_1)
    ok (program.Op.Part w i)
  | program.Op.Join __self_0 =>
    let v ← alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone __self_0
    ok (program.Op.Join v)
  | program.Op.Pick __self_0 __self_1 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    let v ← alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × Bool)) __self_1
    ok (program.Op.Pick w v)

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Op}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Op.Insts.CoreCloneClone : core.clone.Clone program.Op := {
  clone := program.Op.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Op}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Op.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Op := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Op> for large_engine::program::Op}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Op.Insts.CoreCmpPartialEqOp.eq
  (self : program.Op) (other : program.Op) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Op.Drawn __self_0 =>
      match other with
      | program.Op.Drawn __arg1_0 =>
        program.Words.Insts.CoreCmpPartialEqWords.eq __self_0 __arg1_0
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Given => ok true
    | program.Op.Chosen __self_0 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Kept __self_0 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Root __self_0 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Iota __self_0 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Sum __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU64.eq __self_1 __arg1_1)
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
            program.Wire.Insts.CoreCmpPartialEqWire core.cmp.PartialEqU64)
            __self_0 __arg1_0
        else ok false
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Parity __self_0 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity __arg1_0 =>
        program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Cast __self_0 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast __arg1_0 =>
        program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Part __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part __arg1_0 __arg1_1 =>
        let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | program.Op.Join _ => ok true
      | program.Op.Pick _ _ => ok true
    | program.Op.Join __self_0 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq
          program.Wire.Insts.CoreCmpPartialEqWire __self_0 __arg1_0
      | program.Op.Pick _ _ => ok true
    | program.Op.Pick __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ => ok true
      | program.Op.Given => ok true
      | program.Op.Chosen _ => ok true
      | program.Op.Kept _ => ok true
      | program.Op.Root _ => ok true
      | program.Op.Iota _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Parity _ => ok true
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok true
      | program.Op.Join _ => ok true
      | program.Op.Pick __arg1_0 __arg1_1 =>
        let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
            core.cmp.PartialEqUsize core.cmp.PartialEqBool) __self_1 __arg1_1
        else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Op> for large_engine::program::Op}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Op.Insts.CoreCmpPartialEqOp : core.cmp.PartialEq program.Op
  program.Op := {
  eq := program.Op.Insts.CoreCmpPartialEqOp.eq
  ne := core.cmp.PartialEq.ne.trait_default program.Op.Insts.CoreCmpPartialEqOp
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Op}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Op.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Op) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Op}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Op.Insts.CoreCmpEq : core.cmp.Eq program.Op := {
  partialEqInst := program.Op.Insts.CoreCmpPartialEqOp
  assert_fields_are_eq := program.Op.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Node}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Node.Insts.CoreCloneClone.clone
  (self : program.Node) : Result program.Node := do
  let r ← base.Ring.Insts.CoreCloneClone.clone self.ring
  let i ← lift (core.clone.impls.CloneUsize.clone self.count)
  let s ← program.Shape.Insts.CoreCloneClone.clone self.shape
  let o ← program.Op.Insts.CoreCloneClone.clone self.op
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.ready)
  ok { ring := r, count := i, shape := s, op := o, ready := i1 }

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Node}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Node.Insts.CoreCloneClone : core.clone.Clone program.Node := {
  clone := program.Node.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Node}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Node.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Node := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Node> for large_engine::program::Node}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Node.Insts.CoreCmpPartialEqNode.eq
  (self : program.Node) (other : program.Node) : Result Bool := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
  if b
  then
    if self.count = other.count
    then
      let b1 ←
        program.Shape.Insts.CoreCmpPartialEqShape.eq self.shape other.shape
      if b1
      then
        let b2 ← program.Op.Insts.CoreCmpPartialEqOp.eq self.op other.op
        if b2
        then ok (self.ready = other.ready)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Node> for large_engine::program::Node}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Node.Insts.CoreCmpPartialEqNode : core.cmp.PartialEq
  program.Node program.Node := {
  eq := program.Node.Insts.CoreCmpPartialEqNode.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Node.Insts.CoreCmpPartialEqNode
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Node}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Node.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Node) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Node}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Node.Insts.CoreCmpEq : core.cmp.Eq program.Node := {
  partialEqInst := program.Node.Insts.CoreCmpPartialEqNode
  assert_fields_are_eq := program.Node.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Star}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Star.Insts.CoreCloneClone.clone
  (self : program.Star) : Result program.Star := do
  ok self

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Star}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Star.Insts.CoreCloneClone : core.clone.Clone program.Star := {
  clone := program.Star.Insts.CoreCloneClone.clone
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Form}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Form.Insts.CoreCloneClone.clone
  (self : program.Form) : Result program.Form := do
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (program.Wire × program.Wire))
      self.products
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Wire.Insts.CoreCloneClone self.linear
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Star.Insts.CoreCloneClone self.star
  ok { products := v, linear := o, star := o1 }

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Form}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Form.Insts.CoreCloneClone : core.clone.Clone program.Form := {
  clone := program.Form.Insts.CoreCloneClone.clone
}

/-- [large_engine::program::{impl core::default::Default for large_engine::program::Form}::default]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Form.Insts.CoreDefaultDefault.default : Result program.Form := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (program.Wire ×
      program.Wire)
  let o ← core.option.Option.Insts.CoreDefaultDefault.default program.Wire
  let o1 ← core.option.Option.Insts.CoreDefaultDefault.default program.Star
  ok { products := v, linear := o, star := o1 }

/-- Trait implementation: [large_engine::program::{impl core::default::Default for large_engine::program::Form}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Form.Insts.CoreDefaultDefault : core.default.Default program.Form
  := {
  default := program.Form.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Form}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Form := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Star> for large_engine::program::Star}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Star.Insts.CoreCmpPartialEqStar.eq
  (self : program.Star) (other : program.Star) : Result Bool := do
  let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.x other.x
  if b
  then
    let b1 ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.s other.s
    if b1
    then
      if self.period = other.period
      then ok (self.runs = other.runs)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Star> for large_engine::program::Star}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Star.Insts.CoreCmpPartialEqStar : core.cmp.PartialEq
  program.Star program.Star := {
  eq := program.Star.Insts.CoreCmpPartialEqStar.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Star.Insts.CoreCmpPartialEqStar
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Form> for large_engine::program::Form}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Form.Insts.CoreCmpPartialEqForm.eq
  (self : program.Form) (other : program.Form) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
      program.Wire.Insts.CoreCmpPartialEqWire
      program.Wire.Insts.CoreCmpPartialEqWire) self.products other.products
  if b
  then
    let b1 ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        program.Wire.Insts.CoreCmpPartialEqWire self.linear other.linear
    if b1
    then
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        program.Star.Insts.CoreCmpPartialEqStar self.star other.star
    else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Form> for large_engine::program::Form}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq
  program.Form program.Form := {
  eq := program.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Form.Insts.CoreCmpPartialEqForm
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Form}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Form}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Form.Insts.CoreCmpEq : core.cmp.Eq program.Form := {
  partialEqInst := program.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := program.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [large_engine::program::{impl core::marker::Copy for large_engine::program::Star}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Star.Insts.CoreMarkerCopy : core.marker.Copy program.Star := {
  cloneInst := program.Star.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Star}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Star.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Star := {
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Star}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Star.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Star) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Star}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Star.Insts.CoreCmpEq : core.cmp.Eq program.Star := {
  partialEqInst := program.Star.Insts.CoreCmpPartialEqStar
  assert_fields_are_eq := program.Star.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::To}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.To.Insts.CoreCloneClone.clone
  (self : program.To) : Result program.To := do
  ok self

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::To}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.To.Insts.CoreCloneClone : core.clone.Clone program.To := {
  clone := program.To.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::Copy for large_engine::program::To}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.To.Insts.CoreMarkerCopy : core.marker.Copy program.To := {
  cloneInst := program.To.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::To}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.To.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.To := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::To> for large_engine::program::To}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.To.Insts.CoreCmpPartialEqTo.eq
  (self : program.To) (other : program.To) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.To.Rows => ok true
    | program.To.Plain => ok true
    | program.To.Slots => ok true
    | program.To.Equal => ok true
    | program.To.Same __self_0 =>
      match other with
      | program.To.Rows => ok true
      | program.To.Plain => ok true
      | program.To.Slots => ok true
      | program.To.Equal => ok true
      | program.To.Same __arg1_0 =>
        program.Shape.Insts.CoreCmpPartialEqShape.eq __self_0 __arg1_0
      | program.To.Load => ok true
      | program.To.Packed => ok true
      | program.To.Coordinates _ => ok true
      | program.To.Level => ok true
    | program.To.Load => ok true
    | program.To.Packed => ok true
    | program.To.Coordinates __self_0 =>
      match other with
      | program.To.Rows => ok true
      | program.To.Plain => ok true
      | program.To.Slots => ok true
      | program.To.Equal => ok true
      | program.To.Same _ => ok true
      | program.To.Load => ok true
      | program.To.Packed => ok true
      | program.To.Coordinates __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.To.Level => ok true
    | program.To.Level => ok true
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::To> for large_engine::program::To}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.To.Insts.CoreCmpPartialEqTo : core.cmp.PartialEq program.To
  program.To := {
  eq := program.To.Insts.CoreCmpPartialEqTo.eq
  ne := core.cmp.PartialEq.ne.trait_default program.To.Insts.CoreCmpPartialEqTo
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::To}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.To.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.To) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::To}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.To.Insts.CoreCmpEq : core.cmp.Eq program.To := {
  partialEqInst := program.To.Insts.CoreCmpPartialEqTo
  assert_fields_are_eq := program.To.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{large_engine::program::To}::wide]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.To.wide (self : program.To) : Result Bool := do
  match self with
  | program.To.Rows => ok false
  | program.To.Plain => ok false
  | program.To.Slots => ok false
  | program.To.Equal => ok false
  | program.To.Same _ => ok false
  | program.To.Load => ok false
  | program.To.Packed => ok false
  | program.To.Coordinates _ => ok true
  | program.To.Level => ok true

/-- [large_engine::program::{large_engine::program::To}::same]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.To.same (self : program.To) : Result Bool := do
  match self with
  | program.To.Rows => ok false
  | program.To.Plain => ok false
  | program.To.Slots => ok false
  | program.To.Equal => ok false
  | program.To.Same _ => ok true
  | program.To.Load => ok false
  | program.To.Packed => ok false
  | program.To.Coordinates _ => ok false
  | program.To.Level => ok false

/-- [large_engine::program::{large_engine::program::To}::takes]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.To.takes
  (self : program.To) (ring : base.Ring) (count : Std.Usize) :
  Result Bool
  := do
  match self with
  | program.To.Rows =>
    let b ←
      core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
        ring base.Ring.Q
    if b
    then core.num.Usize.is_multiple_of count 4#usize
    else ok false
  | program.To.Plain => ok true
  | program.To.Slots =>
    core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
      ring base.Ring.Q
  | program.To.Equal => ok true
  | program.To.Same shape =>
    let b ←
      program.Shape.Insts.CoreCmpPartialEqShape.eq shape program.Shape.OnePlain
    if b
    then ok true
    else program.Shape.Insts.CoreCmpPartialEqShape.eq shape program.Shape.Equal
  | program.To.Load => ok true
  | program.To.Packed =>
    core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
      ring base.Ring.Q
  | program.To.Coordinates per =>
    let o ← base.Ring.wider ring
    let b := core.option.Option.is_some o
    if b
    then
      if per = 1#usize
      then core.num.Usize.is_multiple_of count per
      else
        if per = 8#usize
        then core.num.Usize.is_multiple_of count per
        else ok false
    else ok false
  | program.To.Level =>
    let o ← base.Ring.wider ring
    let b := core.option.Option.is_some o
    if b
    then core.num.Usize.is_multiple_of count 8#usize
    else ok false

/-- [large_engine::program::{large_engine::program::To}::gives]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.To.gives
  (self : program.To) (terms : points.Terms) (ring : base.Ring)
  (count : Std.Usize) :
  Result (program.Shape × Std.Usize)
  := do
  let values ← points.Terms.values terms ring
  match self with
  | program.To.Rows =>
    let i ← values * count
    let i1 ← i / 4#usize
    ok (program.Shape.OneLanes, i1)
  | program.To.Plain => let i ← values * count
                        ok (program.Shape.OnePlain, i)
  | program.To.Slots =>
    let i ← terms.slots * count
    ok (program.Shape.OneLanes, i)
  | program.To.Equal => let i ← values * count
                        ok (program.Shape.Equal, i)
  | program.To.Same shape => ok (shape, count)
  | program.To.Load =>
    let i ← base.Ring.lanes ring
    let i1 ← i * count
    ok (program.Shape.Equal, i1)
  | program.To.Packed => let i ← 4#usize * count
                         ok (program.Shape.Plain, i)
  | program.To.Coordinates per =>
    let i ← 4#usize * count
    let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize per 1#usize
    let i2 ← i / i1
    ok (program.Shape.Whole, i2)
  | program.To.Level => let i ← count / 8#usize
                        ok (program.Shape.Level, i)

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Kind}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Kind.Insts.CoreCloneClone.clone
  (self : program.Kind) : Result program.Kind := do
  match self with
  | program.Kind.Gate __self_0 =>
    let w ← program.Words.Insts.CoreCloneClone.clone __self_0
    ok (program.Kind.Gate w)
  | program.Kind.Lift __self_0 __self_1 __self_2 __self_3 __self_4 __self_5 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_1
    let b ← lift (core.clone.impls.CloneBool.clone __self_2)
    let w1 ← program.Words.Insts.CoreCloneClone.clone __self_3
    let o ←
      core.option.Option.Insts.CoreCloneClone.clone
        program.Words.Insts.CoreCloneClone __self_4
    let w2 ← program.Wire.Insts.CoreCloneClone.clone __self_5
    ok (program.Kind.Lift i w b w1 o w2)
  | program.Kind.Values __self_0 __self_1 =>
    let t ← program.To.Insts.CoreCloneClone.clone __self_0
    let w ← program.Words.Insts.CoreCloneClone.clone __self_1
    ok (program.Kind.Values t w)

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Kind}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Kind.Insts.CoreCloneClone : core.clone.Clone program.Kind := {
  clone := program.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Kind}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Kind := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Kind> for large_engine::program::Kind}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : program.Kind) (other : program.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Kind.Gate __self_0 =>
      match other with
      | program.Kind.Gate __arg1_0 =>
        program.Words.Insts.CoreCmpPartialEqWords.eq __self_0 __arg1_0
      | program.Kind.Lift _ _ _ _ _ _ => fail panic
      | program.Kind.Values _ _ => fail panic
    | program.Kind.Lift __self_0 __self_1 __self_2 __self_3 __self_4 __self_5
      =>
      match other with
      | program.Kind.Gate _ => fail panic
      | program.Kind.Lift __arg1_0 __arg1_1 __arg1_2 __arg1_3 __arg1_4 __arg1_5
        =>
        let b ← core.cmp.impls.PartialEqBool.eq __self_2 __arg1_2
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
          if b1
          then
            let b2 ←
              program.Wire.Insts.CoreCmpPartialEqWire.eq __self_1 __arg1_1
            if b2
            then
              let b3 ←
                program.Words.Insts.CoreCmpPartialEqWords.eq __self_3 __arg1_3
              if b3
              then
                let b4 ←
                  core.option.Option.Insts.CoreCmpPartialEqOption.eq
                    program.Words.Insts.CoreCmpPartialEqWords __self_4 __arg1_4
                if b4
                then
                  program.Wire.Insts.CoreCmpPartialEqWire.eq __self_5 __arg1_5
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      | program.Kind.Values _ _ => fail panic
    | program.Kind.Values __self_0 __self_1 =>
      match other with
      | program.Kind.Gate _ => fail panic
      | program.Kind.Lift _ _ _ _ _ _ => fail panic
      | program.Kind.Values __arg1_0 __arg1_1 =>
        let b ← program.To.Insts.CoreCmpPartialEqTo.eq __self_0 __arg1_0
        if b
        then program.Words.Insts.CoreCmpPartialEqWords.eq __self_1 __arg1_1
        else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Kind> for large_engine::program::Kind}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq
  program.Kind program.Kind := {
  eq := program.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Kind.Insts.CoreCmpPartialEqKind
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Kind}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Kind}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Kind.Insts.CoreCmpEq : core.cmp.Eq program.Kind := {
  partialEqInst := program.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := program.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Step}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Step.Insts.CoreCloneClone.clone
  (self : program.Step) : Result program.Step := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.round)
  let k ← program.Kind.Insts.CoreCloneClone.clone self.kind
  let r ← base.Ring.Insts.CoreCloneClone.clone self.ring
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.count)
  let f ← program.Form.Insts.CoreCloneClone.clone self.form
  let w ← program.Wire.Insts.CoreCloneClone.clone self.out
  ok { round := i, kind := k, ring := r, count := i1, form := f, out := w }

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Step}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Step.Insts.CoreCloneClone : core.clone.Clone program.Step := {
  clone := program.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Step}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Step := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Step> for large_engine::program::Step}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Step.Insts.CoreCmpPartialEqStep.eq
  (self : program.Step) (other : program.Step) : Result Bool := do
  if self.round = other.round
  then
    let b ← program.Kind.Insts.CoreCmpPartialEqKind.eq self.kind other.kind
    if b
    then
      let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
      if b1
      then
        if self.count = other.count
        then
          let b2 ←
            program.Form.Insts.CoreCmpPartialEqForm.eq self.form other.form
          if b2
          then program.Wire.Insts.CoreCmpPartialEqWire.eq self.out other.out
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Step> for large_engine::program::Step}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq
  program.Step program.Step := {
  eq := program.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Step.Insts.CoreCmpPartialEqStep
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Step}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Step}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Step.Insts.CoreCmpEq : core.cmp.Eq program.Step := {
  partialEqInst := program.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := program.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Rows}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Rows.Insts.CoreCloneClone.clone
  (self : program.Rows) : Result program.Rows := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.blocks
  let w ← program.Wire.Insts.CoreCloneClone.clone self.x0
  let w1 ← program.Wire.Insts.CoreCloneClone.clone self.y0
  let v1 ←
    alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone self.masks
  let w2 ← program.Wire.Insts.CoreCloneClone.clone self.beta
  let w3 ← program.Wire.Insts.CoreCloneClone.clone self.last
  let w4 ← program.Words.Insts.CoreCloneClone.clone self.cover
  ok
    {
      blocks := v,
      x0 := w,
      y0 := w1,
      masks := v1,
      beta := w2,
      last := w3,
      cover := w4
    }

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Rows}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Rows.Insts.CoreCloneClone : core.clone.Clone program.Rows := {
  clone := program.Rows.Insts.CoreCloneClone.clone
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Test}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Test.Insts.CoreCloneClone.clone
  (self : program.Test) : Result program.Test := do
  let r ← base.Ring.Insts.CoreCloneClone.clone self.ring
  let w ← program.Wire.Insts.CoreCloneClone.clone self.form
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Rows.Insts.CoreCloneClone self.rows
  ok { ring := r, form := w, rows := o }

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Test}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Test.Insts.CoreCloneClone : core.clone.Clone program.Test := {
  clone := program.Test.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Test}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Test.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Test := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Rows> for large_engine::program::Rows}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Rows.Insts.CoreCmpPartialEqRows.eq
  (self : program.Rows) (other : program.Rows) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.blocks
      other.blocks
  if b
  then
    let b1 ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.x0 other.x0
    if b1
    then
      let b2 ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.y0 other.y0
      if b2
      then
        let b3 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            program.Wire.Insts.CoreCmpPartialEqWire self.masks other.masks
        if b3
        then
          let b4 ←
            program.Wire.Insts.CoreCmpPartialEqWire.eq self.beta other.beta
          if b4
          then
            let b5 ←
              program.Wire.Insts.CoreCmpPartialEqWire.eq self.last other.last
            if b5
            then
              program.Words.Insts.CoreCmpPartialEqWords.eq self.cover
                other.cover
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Rows> for large_engine::program::Rows}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Rows.Insts.CoreCmpPartialEqRows : core.cmp.PartialEq
  program.Rows program.Rows := {
  eq := program.Rows.Insts.CoreCmpPartialEqRows.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Rows.Insts.CoreCmpPartialEqRows
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Test> for large_engine::program::Test}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Test.Insts.CoreCmpPartialEqTest.eq
  (self : program.Test) (other : program.Test) : Result Bool := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
  if b
  then
    let b1 ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.form other.form
    if b1
    then
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        program.Rows.Insts.CoreCmpPartialEqRows self.rows other.rows
    else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Test> for large_engine::program::Test}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Test.Insts.CoreCmpPartialEqTest : core.cmp.PartialEq
  program.Test program.Test := {
  eq := program.Test.Insts.CoreCmpPartialEqTest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Test.Insts.CoreCmpPartialEqTest
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Test}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Test.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Test) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Test}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Test.Insts.CoreCmpEq : core.cmp.Eq program.Test := {
  partialEqInst := program.Test.Insts.CoreCmpPartialEqTest
  assert_fields_are_eq := program.Test.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Rows}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Rows.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Rows := {
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Rows}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Rows.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Rows) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Rows}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Rows.Insts.CoreCmpEq : core.cmp.Eq program.Rows := {
  partialEqInst := program.Rows.Insts.CoreCmpPartialEqRows
  assert_fields_are_eq := program.Rows.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::SUMS]
    Source: 'large-engine/src/program.rs' -/
@[global_simps, irreducible] def _root_.large_engine.program.SUMS : Std.Usize := 32#usize

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Plan}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.Insts.CoreCloneClone.clone
  (self : program.Plan) : Result program.Plan := do
  let t ← points.Terms.Insts.CoreCloneClone.clone self.terms
  let v ← alloc.vec.CloneVec.clone program.Node.Insts.CoreCloneClone self.nodes
  let v1 ←
    alloc.vec.CloneVec.clone program.Step.Insts.CoreCloneClone self.steps
  let v2 ←
    alloc.vec.CloneVec.clone (BuiltinClone (program.Code × Std.Usize))
      self.pools
  let i ← lift (core.clone.impls.CloneUsize.clone self.last)
  let v3 ←
    alloc.vec.CloneVec.clone program.Test.Insts.CoreCloneClone self.tests
  let b ← lift (core.clone.impls.CloneBool.clone self.groups)
  let b1 ← lift (core.clone.impls.CloneBool.clone self.values)
  ok
    {
      terms := t,
      nodes := v,
      steps := v1,
      pools := v2,
      last := i,
      tests := v3,
      groups := b,
      values := b1
    }

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Plan}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Plan.Insts.CoreCloneClone : core.clone.Clone program.Plan := {
  clone := program.Plan.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::StructuralPartialEq for large_engine::program::Plan}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Plan.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Plan := {
}

/-- [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Plan> for large_engine::program::Plan}::eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.Insts.CoreCmpPartialEqPlan.eq
  (self : program.Plan) (other : program.Plan) : Result Bool := do
  if self.groups = other.groups
  then
    if self.values = other.values
    then
      let b ←
        points.Terms.Insts.CoreCmpPartialEqTerms.eq self.terms other.terms
      if b
      then
        let b1 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            program.Node.Insts.CoreCmpPartialEqNode self.nodes other.nodes
        if b1
        then
          let b2 ←
            alloc.vec.partial_eq.PartialEqVec.eq
              program.Step.Insts.CoreCmpPartialEqStep self.steps other.steps
          if b2
          then
            let b3 ←
              alloc.vec.partial_eq.PartialEqVec.eq
                (Pair.Insts.CoreCmpPartialEqPair
                program.Code.Insts.CoreCmpPartialEqCode
                core.cmp.PartialEqUsize) self.pools other.pools
            if b3
            then
              if self.last = other.last
              then
                alloc.vec.partial_eq.PartialEqVec.eq
                  program.Test.Insts.CoreCmpPartialEqTest self.tests
                  other.tests
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::program::{impl core::cmp::PartialEq<large_engine::program::Plan> for large_engine::program::Plan}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
impl_def program.Plan.Insts.CoreCmpPartialEqPlan : core.cmp.PartialEq
  program.Plan program.Plan := {
  eq := program.Plan.Insts.CoreCmpPartialEqPlan.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Plan.Insts.CoreCmpPartialEqPlan
}

/-- [large_engine::program::{impl core::cmp::Eq for large_engine::program::Plan}::assert_fields_are_eq]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Plan) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::program::{impl core::cmp::Eq for large_engine::program::Plan}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Plan.Insts.CoreCmpEq : core.cmp.Eq program.Plan := {
  partialEqInst := program.Plan.Insts.CoreCmpPartialEqPlan
  assert_fields_are_eq := program.Plan.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::program::{impl core::clone::Clone for large_engine::program::Lifted}::clone]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Lifted.Insts.CoreCloneClone.clone
  (self : program.Lifted) : Result program.Lifted := do
  ok self

/-- Trait implementation: [large_engine::program::{impl core::clone::Clone for large_engine::program::Lifted}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Lifted.Insts.CoreCloneClone : core.clone.Clone program.Lifted := {
  clone := program.Lifted.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::program::{impl core::marker::Copy for large_engine::program::Lifted}]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Lifted.Insts.CoreMarkerCopy : core.marker.Copy program.Lifted := {
  cloneInst := program.Lifted.Insts.CoreCloneClone
}

/-- [large_engine::program::{large_engine::program::Lifted}::factors]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Lifted.impl.factors
  (self : program.Lifted) : Result (Option (program.Wire × program.Wire)) := do
  if self.loose = 0#usize
  then ok (some self.factors)
  else ok none

/-- [large_engine::program::loose]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.loose (ring : base.Ring) (m : Std.Usize) : Result Std.Usize := do
  let i ← base.Ring.bits ring
  let i1 ← lift (core.num.Usize.saturating_sub i m)
  core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 63#usize

/-- [large_engine::program::{large_engine::program::Program}::new]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.new (terms : points.Terms) : Result program.Program := do
  let b ← points.Terms.valid terms
  ok
    {
      plan :=
        {
          terms,
          nodes := (alloc.vec.Vec.new program.Node),
          steps := (alloc.vec.Vec.new program.Step),
          pools := (alloc.vec.Vec.new (program.Code × Std.Usize)),
          last := 2#usize,
          tests := (alloc.vec.Vec.new program.Test),
          groups := false,
          values := false
        },
      refused := (¬ b)
    }

/-- [large_engine::program::{large_engine::program::Program}::need]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.need
  (self : program.Program) (good : Bool) : Result program.Program := do
  ok { self with refused := (self.refused || (¬ good)) }

/-- [large_engine::program::{large_engine::program::Program}::node]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.node
  (self : program.Program) (ring : base.Ring) (count : Std.Usize)
  (shape : program.Shape) (op : program.Op) (ready : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let self1 ← program.Program.need self (count > 0#usize)
  let v ←
    alloc.vec.Vec.push self1.plan.nodes ({ ring, count, shape, op, ready } :
      program.Node)
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  ok (i1, { self1 with plan := { self1.plan with nodes := v } })

/-- [large_engine::program::{large_engine::program::Plan}::supply]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.supply (self : program.Plan) : Result Std.Usize := do
  let b ← alloc.vec.Vec.is_empty Global self.tests
  if b
  then ok (alloc.vec.Vec.len self.nodes)
  else
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        self.tests 0#usize
    match t.rows with
    | none =>
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Test) self.tests 0#usize
      let i := t1.form
      ok i
    | some rows => let i := rows.x0
                   ok i

/-- [large_engine::program::{large_engine::program::Plan}::root]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.root (self : program.Plan) (i : Std.Usize) : Result Bool := do
  let i1 := alloc.vec.Vec.len self.nodes
  if i < i1
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes i
    match n.op with
    | program.Op.Drawn _ => ok false
    | program.Op.Given => ok false
    | program.Op.Chosen _ => ok false
    | program.Op.Kept _ => ok false
    | program.Op.Root _ => ok true
    | program.Op.Iota _ => ok false
    | program.Op.Sum _ _ => ok false
    | program.Op.Parity _ => ok false
    | program.Op.Cast _ => ok false
    | program.Op.Part _ _ => ok false
    | program.Op.Join _ => ok false
    | program.Op.Pick _ _ => ok false
  else ok false

/-- [large_engine::program::{large_engine::program::Plan}::open]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.open
  (self : program.Plan) (w : program.Wire) : Result Bool := do
  let i := alloc.vec.Vec.len self.nodes
  if w < i
  then
    let i1 ← program.Plan.supply self
    if w < i1
    then
      let b ← program.Plan.root self w
      if b
      then ok false
      else let i2 ← w + 1#usize
           let b1 ← program.Plan.root self i2
           ok (¬ b1)
    else ok false
  else ok false

/-- [large_engine::program::{large_engine::program::Program}::at]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.at
  (self : program.Program) (w : Option program.Wire) :
  Result (program.Node × program.Program)
  := do
  match w with
  | none =>
    ok
      ({
         ring := base.Ring.Bit,
         count := 1#usize,
         shape := program.Shape.Lanes,
         op := program.Op.Given,
         ready := 0#usize
       }, { self with refused := true })
  | some w1 =>
    let i := alloc.vec.Vec.len self.plan.nodes
    if w1 < i
    then
      let b ← program.Plan.open self.plan w1
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.plan.nodes w1
      let n1 ← program.Node.Insts.CoreCloneClone.clone n
      ok (n1, { self with refused := (self.refused || (¬ b)) })
    else
      ok
        ({
           ring := base.Ring.Bit,
           count := 1#usize,
           shape := program.Shape.Lanes,
           op := program.Op.Given,
           ready := 0#usize
         }, { self with refused := true })

/-- [large_engine::program::{large_engine::program::Program}::words]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.words_loop.body
  (self : program.Program) (code : program.Code) (pool : Std.Usize) :
  Result (ControlFlow Std.Usize (points.Terms × (alloc.vec.Vec program.Node) ×
    (alloc.vec.Vec program.Step) × (alloc.vec.Vec (program.Code × Std.Usize)) ×
    Std.Usize × (alloc.vec.Vec program.Test) × Bool × Bool × Bool × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.plan.pools
  if pool < i
  then
    let (c, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Code
        × Std.Usize)) self.plan.pools pool
    let b ←
      core.cmp.PartialEq.ne.trait_default
        program.Code.Insts.CoreCmpPartialEqCode c code
    if b
    then let pool1 ← pool + 1#usize
         ok (cont pool1)
    else
      ok (done (self.plan.terms, self.plan.nodes, self.plan.steps,
        self.plan.pools, self.plan.last, self.plan.tests, self.plan.groups,
        self.plan.values, self.refused, pool))
  else
    ok (done (self.plan.terms, self.plan.nodes, self.plan.steps,
      self.plan.pools, self.plan.last, self.plan.tests, self.plan.groups,
      self.plan.values, self.refused, pool))

/-- [large_engine::program::{large_engine::program::Program}::words]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.words_loop
  (self : program.Program) (code : program.Code) (pool : Std.Usize) :
  Result (points.Terms × (alloc.vec.Vec program.Node) × (alloc.vec.Vec
    program.Step) × (alloc.vec.Vec (program.Code × Std.Usize)) × Std.Usize ×
    (alloc.vec.Vec program.Test) × Bool × Bool × Bool × Std.Usize)
  := do
  loop
    (fun pool1 => program.Program.words_loop.body self code pool1)
    pool

/-- [large_engine::program::{large_engine::program::Program}::words]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.words
  (self : program.Program) (code : program.Code) (count : Std.Usize) :
  Result (program.Words × program.Program)
  := do
  let (t, v, v1, v2, i, v3, b, b1, b2, pool) ←
    program.Program.words_loop self code 0#usize
  let i1 := alloc.vec.Vec.len v2
  let v4 ← if pool = i1
           then alloc.vec.Vec.push v2 (code, 0#usize)
           else ok v2
  let ((c, i2), index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (program.Code × Std.Usize)) v4 pool
  let i3 ← i2 + count
  let v5 := index_mut_back (c, i3)
  let (_, i4) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Code ×
      Std.Usize)) v5 pool
  let i5 ← i4 - count
  ok ({ pool, «at» := i5 },
    {
      plan :=
        {
          terms := t,
          nodes := v,
          steps := v1,
          pools := v5,
          last := i,
          tests := v3,
          groups := b,
          values := b1
        },
      refused := b2
    })

/-- [large_engine::program::{large_engine::program::Program}::admits]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.admits
  (self : program.Program) (ring : base.Ring) (shape : program.Shape) :
  Result Bool
  := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Huge
  if b
  then program.Shape.Insts.CoreCmpPartialEqShape.eq shape program.Shape.Whole
  else
    match shape with
    | program.Shape.Lanes => ok true
    | program.Shape.Whole => ok true
    | program.Shape.Equal => ok true
    | program.Shape.Plain =>
      core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
        ring base.Ring.Q
    | program.Shape.Level => ok false
    | program.Shape.Low k =>
      let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Q
      if b1
      then if k >= 1#usize
           then ok (k <= self.plan.terms.slots)
           else ok false
      else ok false
    | program.Shape.OneLanes => ok true
    | program.Shape.OneWhole => ok true
    | program.Shape.OnePlain => ok true
    | program.Shape.OneTrace =>
      core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
        ring base.Ring.Q

/-- [large_engine::program::{large_engine::program::Program}::on_groups]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.on_groups
  (self : program.Program) : Result program.Program := do
  ok { self with plan := { self.plan with groups := true } }

/-- [large_engine::program::{large_engine::program::Program}::by_values]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.by_values
  (self : program.Program) : Result program.Program := do
  let b ← alloc.vec.Vec.is_empty Global self.plan.steps
  let self1 ← program.Program.need self b
  ok { self1 with plan := { self1.plan with values := true } }

/-- [large_engine::program::{large_engine::program::Program}::count]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.count
  (self : program.Program) (w : program.Wire) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.plan.nodes
  if w < i
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    ok n.count
  else ok 1#usize

/-- [large_engine::program::{large_engine::program::Program}::source]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.source
  (self : program.Program) (ring : base.Ring) (shape : program.Shape)
  (count : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.Program.admits self ring shape
  let self1 ← program.Program.need self b
  let (words, self2) ←
    program.Program.words self1 (program.Code.Source ring shape) count
  program.Program.node self2 ring count shape (program.Op.Drawn words) 1#usize

/-- [large_engine::program::{large_engine::program::Program}::given]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.given
  (self : program.Program) (ring : base.Ring) (shape : program.Shape)
  (count : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.Program.admits self ring shape
  let good : Bool ←
    if b
    then
      core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
        ring base.Ring.Huge
    else ok false
  let self1 ← program.Program.need self good
  program.Program.node self1 ring count shape program.Op.Given 0#usize

/-- [large_engine::program::{large_engine::program::Program}::chosen]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.chosen
  (self : program.Program) (ring : base.Ring) (shape : program.Shape)
  (count : Std.Usize) (run1 : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.Shape.laned shape
  let (self1, good) ←
    if b
    then
      if run1 > 0#usize
      then ok (self, decide (self.plan.terms.slots > 1#usize))
      else ok (self, false)
    else ok (self, false)
  let self2 ← program.Program.need self1 good
  let b1 ←
    core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
      ring base.Ring.Huge
  let self3 ← program.Program.need self2 b1
  program.Program.node self3 ring count shape (program.Op.Chosen run1) 1#usize

/-- [large_engine::program::{large_engine::program::Program}::sum]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.sum_loop.body
  (parts : Slice (program.Wire × Std.U64)) (r : base.Ring) (i : Std.Usize)
  (most : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (ready : Std.Usize) (shape : program.Shape) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize × program.Shape) (program.Program × Std.Usize × program.Shape))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ready, shape))
  | some i1 =>
    let (w, _) ← Slice.index_usize parts i1
    let (node, self1) ← program.Program.at self (some w)
    let ready1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize ready node.ready
    let b ←
      program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape
        program.Shape.Equal
    let shape1 ← if b
                 then ok shape
                 else ok program.Shape.Lanes
    let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring r
    let good : Bool ←
      if b1
      then
        if node.count = i
        then do
             let (_, i2) ← Slice.index_usize parts i1
             ok (i2 <= most)
        else ok false
      else ok false
    let b2 ← program.Shape.laned node.shape
    let self2 ← program.Program.need self1 (good && b2)
    ok (cont (iter1, self2, ready1, shape1))

/-- [large_engine::program::{large_engine::program::Program}::sum]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.sum_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice (program.Wire × Std.U64)) (r : base.Ring) (i : Std.Usize)
  (ready : Std.Usize) (shape : program.Shape) (most : Std.U64) :
  Result (program.Program × Std.Usize × program.Shape)
  := do
  loop
    (fun (iter1, self1, ready1, shape1) => program.Program.sum_loop.body parts
      r i most iter1 self1 ready1 shape1)
    (iter, self, ready, shape)

/-- [large_engine::program::{large_engine::program::Program}::sum]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.sum
  (self : program.Program) (parts : Slice (program.Wire × Std.U64))
  (constant : Std.U64) :
  Result (program.Wire × program.Program)
  := do
  let b ← core.slice.Slice.is_empty parts
  let head ←
    if b
    then ok none
    else do
         let (w, _) ← Slice.index_usize parts 0#usize
         ok (some w)
  let (first, self1) ← program.Program.at self head
  let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq first.ring base.Ring.Q
  let most ←
    if b1
    then do
         let i ← lift (UScalar.cast .U64 mldsa.ring.Q)
         i - 1#u64
    else ok core.num.U64.MAX
  let self2 ← program.Program.need self1 (constant <= most)
  let i := Slice.len parts
  let (self3, ready, shape) ←
    program.Program.sum_loop { start := 0#usize, «end» := i } self2 parts
      first.ring first.count 0#usize program.Shape.Equal most
  let v ←
    alloc.slice.Slice.to_vec (BuiltinClone (program.Wire × Std.U64)) parts
  program.Program.node self3 first.ring first.count shape (program.Op.Sum v
    constant) ready

/-- [large_engine::program::{large_engine::program::Program}::part]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.part
  (self : program.Program) (w : program.Wire) («from» : Std.Usize)
  (count : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let (node, self1) ← program.Program.at self (some w)
  let good : Bool ←
    if «from» <= node.count
    then do
         let i ← node.count - «from»
         ok (count <= i)
    else ok false
  let self2 ← program.Program.need self1 good
  program.Program.node self2 node.ring count node.shape (program.Op.Part w
    «from») node.ready

/-- [large_engine::program::{large_engine::program::Program}::join]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.join_loop.body
  (parts : Slice program.Wire) (first : program.Node)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ready : Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize × Std.Usize) (program.Program × program.Node × Std.Usize ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, first, ready, count))
  | some i =>
    let w ← Slice.index_usize parts i
    let (node, self1) ← program.Program.at self (some w)
    let ready1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize ready node.ready
    let count1 ← count + node.count
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring first.ring
    let good : Bool ←
      if b
      then program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape first.shape
      else ok false
    let self2 ← program.Program.need self1 good
    ok (cont (iter1, self2, ready1, count1))

/-- [large_engine::program::{large_engine::program::Program}::join]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.join_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice program.Wire) (first : program.Node) (ready : Std.Usize)
  (count : Std.Usize) :
  Result (program.Program × program.Node × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, self1, ready1, count1) => program.Program.join_loop.body parts
      first iter1 self1 ready1 count1)
    (iter, self, ready, count)

/-- [large_engine::program::{large_engine::program::Program}::join]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.join
  (self : program.Program) (parts : Slice program.Wire) :
  Result (program.Wire × program.Program)
  := do
  let b ← core.slice.Slice.is_empty parts
  let head ←
    if b
    then ok none
    else do
         let w ← Slice.index_usize parts 0#usize
         ok (some w)
  let (first, self1) ← program.Program.at self head
  let i := Slice.len parts
  let (self2, first1, ready, count) ←
    program.Program.join_loop { start := 0#usize, «end» := i } self1 parts
      first 0#usize 0#usize
  let v ← alloc.slice.Slice.to_vec program.Wire.Insts.CoreCloneClone parts
  program.Program.node self2 first1.ring count first1.shape (program.Op.Join v)
    ready

/-- [large_engine::program::{large_engine::program::Program}::pick]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.pick_loop.body
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) (node : program.Node)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    (program.Program × program.Node))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, node))
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) lanes i
    let self1 ← program.Program.need self (i1 < node.count)
    ok (cont (iter1, self1))

/-- [large_engine::program::{large_engine::program::Program}::pick]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.pick_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) (node : program.Node) :
  Result (program.Program × program.Node)
  := do
  loop
    (fun (iter1, self1) => program.Program.pick_loop.body lanes node iter1
      self1)
    (iter, self)

/-- [large_engine::program::{large_engine::program::Program}::pick]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.pick
  (self : program.Program) (w : program.Wire)
  (lanes : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (program.Wire × program.Program)
  := do
  let (node, self1) ← program.Program.at self (some w)
  let i := alloc.vec.Vec.len lanes
  let (self2, node1) ←
    program.Program.pick_loop { start := 0#usize, «end» := i } self1 lanes node
  let b ← program.Shape.laned node1.shape
  let self3 ← program.Program.need self2 b
  let i1 := alloc.vec.Vec.len lanes
  program.Program.node self3 node1.ring i1 node1.shape (program.Op.Pick w
    lanes) node1.ready

/-- [large_engine::program::{large_engine::program::Program}::read]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.read_loop0.body
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let s ← lift (Array.to_slice (Array.make 2#usize [ w, w1 ]))
    let all1 ←
      alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone all s
    ok (cont (iter1, all1))

/-- [large_engine::program::{large_engine::program::Program}::read]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.read_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (all : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => program.Program.read_loop0.body v iter1 all1)
    (iter, all)

/-- [large_engine::program::{large_engine::program::Program}::read]: loop body 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.read_loop1.body
  (o : Option program.Star) (equal : Bool) (all : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : base.Ring) (count : Std.Usize) (ready : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    base.Ring × Std.Usize × Std.Usize) (program.Program × base.Ring × Std.Usize
    × Std.Usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (self, ring, count, ready))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all i
    let (node, self1) ← program.Program.at self (some w)
    let (self2, iter2, node1, same) ←
      if i = 0#usize
      then ok (self1, iter1, node, true)
      else
        do
        let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring ring
        let (p, r, b1) ←
          if b
          then
            do
            let b2 : Bool ←
              if node.count = count
              then ok true
              else ok (core.option.Option.is_some o)
            ok (self1, iter1, b2)
          else ok (self1, iter1, false)
        ok (p, r, node, b1)
    let (node2, good) ←
      if same
      then
        do
        let b ←
          program.Shape.Insts.CoreCmpPartialEqShape.eq node1.shape
            program.Shape.Equal
        let b1 : Bool ←
          if b
          then ok true
          else
            do
            let b2 ←
              program.Shape.Insts.CoreCmpPartialEqShape.eq node1.shape
                program.Shape.Lanes
            if b2
            then ok (¬ equal)
            else ok false
        ok (node1, b1)
      else ok (node1, false)
    let ready1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize ready node2.ready
    let self3 ← program.Program.need self2 good
    ok (cont (iter2, self3, node2.ring, node2.count, ready1))

/-- [large_engine::program::{large_engine::program::Program}::read]: loop 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.read_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (o : Option program.Star) (equal : Bool) (all : alloc.vec.Vec program.Wire)
  (ring : base.Ring) (count : Std.Usize) (ready : Std.Usize) :
  Result (program.Program × base.Ring × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, self1, ring1, count1, ready1) =>
      program.Program.read_loop1.body o equal all iter1 self1 ring1 count1
      ready1)
    (iter, self, ring, count, ready)

/-- [large_engine::program::{large_engine::program::Program}::read]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.read
  (self : program.Program) (form : program.Form) (equal : Bool) :
  Result ((base.Ring × Std.Usize × Std.Usize) × program.Program)
  := do
  let i := alloc.vec.Vec.len form.products
  let all ←
    program.Program.read_loop0 { start := 0#usize, «end» := i } form.products
      (alloc.vec.Vec.new program.Wire)
  let all1 ←
    match form.linear with
    | none => ok all
    | some w => alloc.vec.Vec.push all w
  let (self1, o, all2) ←
    match form.star with
    | none => ok (self, none, all1)
    | some star =>
      do
      let x ← program.Program.count self star.x
      let s ← program.Program.count self star.s
      let set ← core.num.Usize.saturating_mul star.period star.runs
      let sizes : Bool ←
        if set > 0#usize
        then
          do
          let b ← core.num.Usize.is_multiple_of x set
          if b
          then if s = set
               then ok true
               else ok (s = x)
          else ok false
        else ok false
      let b ← alloc.vec.Vec.is_empty Global all1
      let good : Bool ←
        if b
        then
          if sizes
          then
            if star.period = 128#usize
            then ok true
            else ok (star.period = 256#usize)
          else ok false
        else ok false
      let self2 ← program.Program.need self good
      let (n, self3) ← program.Program.at self2 (some star.x)
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          base.Ring.Insts.CoreCmpPartialEqRing n.ring base.Ring.Q
      let self4 ← program.Program.need self3 b1
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ star.x, star.s ]))
      let all3 ←
        alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone all1
          s1
      ok (self4, form.star, all3)
  let b ← alloc.vec.Vec.is_empty Global all2
  let self2 ← program.Program.need self1 (¬ b)
  let i1 := alloc.vec.Vec.len all2
  let (self3, ring, count, ready) ←
    program.Program.read_loop1 { start := 0#usize, «end» := i1 } self2 o equal
      all2 base.Ring.Bit 1#usize 1#usize
  let count1 ←
    match o with
    | none => ok count
    | some star =>
      do
      let i2 ← program.Program.count self3 star.x
      let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize star.runs 1#usize
      i2 / i3
  let i2 ← ready + 1#usize
  ok ((ring, count1, i2), self3)

/-- [large_engine::program::{large_engine::program::Program}::step]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.step
  (self : program.Program) (round : Std.Usize) (kind : program.Kind)
  (ring : base.Ring) (count : Std.Usize) (form : program.Form)
  (out : program.Wire) :
  Result program.Program
  := do
  let i ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize self.plan.last round
  let v ←
    alloc.vec.Vec.push self.plan.steps ({ round, kind, ring, count, form, out }
      : program.Step)
  ok { self with plan := { self.plan with steps := v, last := i } }

/-- [large_engine::program::{large_engine::program::Program}::keep]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.keep
  (self : program.Program) (form : program.Form) :
  Result (program.Wire × program.Program)
  := do
  let ((ring, count, round), self1) ← program.Program.read self form false
  let b := core.option.Option.is_none form.star
  let self2 ← program.Program.need self1 b
  let (b1, code) ←
    if self2.plan.values
    then ok (true, program.Code.Source ring program.Shape.Lanes)
    else ok (false, program.Code.Gate ring)
  let (words, self3) ←
    program.Program.words
      { self2 with plan := { self2.plan with values := b1 } } code count
  let i := alloc.vec.Vec.len self3.plan.steps
  let (out, self4) ←
    program.Program.node self3 ring count program.Shape.Lanes (program.Op.Kept
      i) round
  let self5 ←
    program.Program.step self4 round (program.Kind.Gate words) ring count form
      out
  ok (out, self5)

/-- [large_engine::program::{large_engine::program::Program}::single]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.single
  (self : program.Program) (form : program.Form) («to» : program.To) :
  Result ((base.Ring × Std.Usize × Std.Usize) × program.Program)
  := do
  let (node, self1) ← program.Program.at self form.linear
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring base.Ring.Q
  let (self2, shape) ←
    if b
    then ok (self1, program.Shape.OnePlain)
    else
      do
      let b1 ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Level
      let s ←
        if b1
        then ok program.Shape.OnePlain
        else ok program.Shape.OneLanes
      ok (self1, s)
  let b1 ← alloc.vec.Vec.is_empty Global form.products
  let good : Bool ←
    if b1
    then
      let b2 := core.option.Option.is_none form.star
      if b2
      then program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape shape
      else ok false
    else ok false
  let self3 ← program.Program.need self2 good
  let i ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize node.ready 1#usize
  let i1 ← i + 1#usize
  ok ((node.ring, node.count, i1), self3)

/-- [large_engine::program::{large_engine::program::Program}::cast]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.cast
  (self : program.Program) (w : program.Wire) :
  Result (program.Wire × program.Program)
  := do
  let (node, self1) ← program.Program.at self (some w)
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring base.Ring.Wide
  let wide : Bool ←
    if b
    then ok true
    else base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring base.Ring.Huge
  let b1 ←
    program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape program.Shape.Whole
  let whole : Bool ←
    if b1
    then ok true
    else
      program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape
        program.Shape.Level
  let self2 ← program.Program.need self1 (wide && whole)
  let b2 ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring base.Ring.Huge
  let ring ← if b2
             then ok base.Ring.Wide
             else ok base.Ring.Small
  program.Program.node self2 ring node.count node.shape (program.Op.Cast w)
    node.ready

/-- [large_engine::program::{large_engine::program::Program}::keep_values]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.keep_values
  (self : program.Program) (form : program.Form) («to» : program.To) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Load
  let loads : Bool ←
    if b
    then ok true
    else program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Level
  let (self1, (ring, count, round)) ←
    if loads
    then
      do
      let (t, self2) ← program.Program.single self form «to»
      ok (self2, t)
    else
      do
      let b1 ← program.To.same «to»
      let (t, self2) ← program.Program.read self form b1
      ok (self2, t)
  let b1 ← program.To.takes «to» ring count
  let self2 ← program.Program.need self1 b1
  let (shape, wires) ← program.To.gives «to» self2.plan.terms ring count
  let b2 ← program.To.wide «to»
  let held ←
    if b2
    then
      do
      let o ← base.Ring.wider ring
      ok (core.option.Option.unwrap_or o ring)
    else ok ring
  let (words, self3) ←
    program.Program.words self2 (program.Code.Source held shape) wires
  let i := alloc.vec.Vec.len self3.plan.steps
  let (out, self4) ←
    program.Program.node self3 held wires shape (program.Op.Kept i) round
  let b3 ← program.To.wide «to»
  let self5 ←
    if b3
    then do
         let (_, self6) ← program.Program.cast self4 out
         ok self6
    else ok self4
  let self6 ←
    program.Program.step self5 round (program.Kind.Values «to» words) ring
      count form out
  ok (out, self6)

/-- [large_engine::program::{large_engine::program::Program}::less]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.less
  (self : program.Program) (ring : base.Ring) (count : Std.Usize)
  (p : (program.Wire × program.Wire)) (round : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let (rho, root) := p
  let s ←
    lift (Array.to_slice
      (Array.make 2#usize [ (rho, 1#u64), (root, core.num.U64.MAX) ]))
  let v ← alloc.slice.Slice.to_vec (BuiltinClone (program.Wire × Std.U64)) s
  program.Program.node self ring count program.Shape.Lanes (program.Op.Sum v
    0#u64) round

/-- [large_engine::program::{large_engine::program::Program}::lift]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.lift
  (self : program.Program) (ring : base.Ring) (m : Std.Usize)
  (form : Option program.Form) (count : Std.Usize) :
  Result (program.Lifted × program.Program)
  := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Small
  let good : Bool ←
    if b
    then
      if m >= 1#usize
      then do
           let i ← base.Ring.bits ring
           ok (m <= i)
      else ok false
    else
      do
      let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Wide
      if b1
      then
        if m >= 1#usize
        then let i ← base.Ring.bits ring
             ok (m <= i)
        else ok false
      else ok false
  let self1 ← program.Program.need self good
  let formed := core.option.Option.is_some form
  let «at» := alloc.vec.Vec.len self1.plan.steps
  let (self2, form1, round) ←
    match form with
    | none => ok (self1, none, 2#usize)
    | some form2 =>
      do
      let ((r, i, round1), self3) ← program.Program.read self1 form2 false
      let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Bit
      let (self4, form3, good1) ←
        if b1
        then
          do
          let (f, b2) ←
            if i = count
            then
              let good2 := core.option.Option.is_none form2.star
              ok (form2, good2)
            else ok (form2, false)
          ok (self3, f, b2)
        else ok (self3, form2, false)
      let self5 ← program.Program.need self4 good1
      ok (self5, some form3, round1)
  let (self3, code) ←
    if formed
    then
      do
      let (b1, c) ←
        if self2.plan.values
        then ok (true, program.Code.Source ring program.Shape.Lanes)
        else ok (false, program.Code.Lift ring)
      ok ({ self2 with plan := { self2.plan with values := b1 } }, c)
    else ok (self2, program.Code.Source ring program.Shape.Lanes)
  let (words, self4) ← program.Program.words self3 code count
  let (rho, self5) ←
    program.Program.node self4 ring count program.Shape.Lanes (program.Op.Drawn
      words) 1#usize
  let (self6, zero) ←
    if self5.plan.values
    then ok (self5, none)
    else
      do
      let (w, self7) ←
        program.Program.words self5 (program.Code.Zero ring false) count
      ok (self7, some w)
  let (root, self7) ←
    program.Program.node self6 ring count program.Shape.Lanes (program.Op.Root
      «at») round
  let (iota, self8) ←
    program.Program.node self7 ring count program.Shape.Lanes (program.Op.Iota
      «at») round
  let f ←
    core.option.Option.unwrap_or_default program.Form.Insts.CoreDefaultDefault
      form1
  let self9 ←
    program.Program.step self8 round (program.Kind.Lift m rho formed words zero
      iota) ring count f root
  let (gap, self10) ← program.Program.less self9 ring count (rho, root) round
  let (bit, self11) ←
    program.Program.node self10 base.Ring.Bit count program.Shape.Lanes
      (program.Op.Parity gap) round
  let i ← program.loose ring m
  ok ({ bit, factors := (iota, gap), loose := i }, self11)

/-- [large_engine::program::{large_engine::program::Program}::weighed]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.weighed
  (self : program.Program) (value : program.Lifted) (weight : Std.U64) :
  Result ((program.Wire × program.Wire) × program.Program)
  := do
  let i ← 1#u64 <<< value.loose
  let i1 ← i - 1#u64
  let i2 ← lift (weight &&& i1)
  let self1 ← program.Program.need self (i2 = 0#u64)
  let (w, w1) := value.factors
  let s ← lift (Array.to_slice (Array.make 1#usize [ (w1, weight) ]))
  let (w2, self2) ← program.Program.sum self1 s 0#u64
  ok ((w, w2), self2)

/-- [large_engine::program::{large_engine::program::Program}::masks_only]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.masks_only_loop0.body
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (iter : core.ops.range.Range Std.Usize) (wide : Bool) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) (Bool ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wide, good))
  | some i =>
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v1 i
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq step.ring base.Ring.Small
    let b1 : Bool ←
      if b
      then
        do
        let i1 := step.out
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i1
        base.Ring.Insts.CoreCmpPartialEqRing.eq n.ring base.Ring.Wide
      else ok false
    let b2 ←
      core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
        step.ring base.Ring.Wide
    ok (cont (iter1, wide || b1, good && b2))

/-- [large_engine::program::{large_engine::program::Program}::masks_only]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.masks_only_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (wide : Bool) (good : Bool) :
  Result (Bool × Bool)
  := do
  loop
    (fun (iter1, wide1, good1) => program.Program.masks_only_loop0.body v v1
      iter1 wide1 good1)
    (iter, wide, good)

/-- [large_engine::program::{large_engine::program::Program}::masks_only]: loop body 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.masks_only_loop1.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b ←
      program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape
        program.Shape.Level
    let (iter2, kept) ←
      if b
      then
        do
        let b1 : Bool ←
          match node.op with
          | program.Op.Drawn _ => ok false
          | program.Op.Given => ok false
          | program.Op.Chosen _ => ok false
          | program.Op.Kept _ => ok true
          | program.Op.Root _ => ok false
          | program.Op.Iota _ => ok false
          | program.Op.Sum _ _ => ok false
          | program.Op.Parity _ => ok false
          | program.Op.Cast _ => ok false
          | program.Op.Part _ _ => ok false
          | program.Op.Join _ => ok false
          | program.Op.Pick _ _ => ok false
        ok (iter1, b1)
      else ok (iter1, false)
    let b1 ←
      core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
        node.ring base.Ring.Wide
    let kept1 : Bool ←
      if b1
      then ok true
      else
        do
        let b2 ←
          program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape
            program.Shape.Whole
        if b2
        then ok true
        else ok kept
    ok (cont (iter2, good && kept1))

/-- [large_engine::program::{large_engine::program::Program}::masks_only]: loop 1:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.masks_only_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.Program.masks_only_loop1.body v iter1 good1)
    (iter, good)

/-- [large_engine::program::{large_engine::program::Program}::masks_only]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.masks_only (self : program.Program) : Result Bool := do
  let i := alloc.vec.Vec.len self.plan.steps
  let (wide, good) ←
    program.Program.masks_only_loop0 { start := 0#usize, «end» := i }
      self.plan.nodes self.plan.steps false true
  let i1 := alloc.vec.Vec.len self.plan.nodes
  let good1 ←
    program.Program.masks_only_loop1 { start := 0#usize, «end» := i1 }
      self.plan.nodes good
  if wide
  then ok good1
  else ok false

/-- [large_engine::program::{large_engine::program::Program}::rows]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.rows_loop.body
  (ring : base.Ring) (blocks : alloc.vec.Vec Std.Usize) (whole : Std.Usize)
  (slots : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (masks : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wire)) (program.Program × (alloc.vec.Vec
    program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, masks))
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        blocks l
    let i1 ← 2#usize * i
    let i2 ← i1 - 2#usize
    let i3 ← core.num.Usize.div_ceil i2 slots
    let i4 ← whole * i3
    let (w, self1) ← program.Program.source self ring program.Shape.Whole i4
    let masks1 ← alloc.vec.Vec.push masks w
    ok (cont (iter1, self1, masks1))

/-- [large_engine::program::{large_engine::program::Program}::rows]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : base.Ring) (blocks : alloc.vec.Vec Std.Usize) (whole : Std.Usize)
  (slots : Std.Usize) (masks : alloc.vec.Vec program.Wire) :
  Result (program.Program × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, self1, masks1) => program.Program.rows_loop.body ring blocks
      whole slots iter1 self1 masks1)
    (iter, self, masks)

/-- [large_engine::program::{large_engine::program::Program}::rows]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.rows
  (self : program.Program) (ring : base.Ring) : Result program.Program := do
  let degree ← base.Ring.degree ring
  let blocks ← check.blocks self.plan ring
  let i ← base.Ring.planes ring
  let whole ← degree / i
  let (x0, self1) ← program.Program.source self ring program.Shape.Whole degree
  let (y0, self2) ←
    program.Program.source self1 ring program.Shape.Whole degree
  let i1 := alloc.vec.Vec.len blocks
  let (self3, masks) ←
    program.Program.rows_loop { start := 0#usize, «end» := i1 } self2 ring
      blocks whole self.plan.terms.slots (alloc.vec.Vec.new program.Wire)
  let (beta, self4) ←
    program.Program.source self3 ring program.Shape.Equal degree
  let (last, self5) ←
    program.Program.source self4 ring program.Shape.OneWhole whole
  let (cover, self6) ←
    program.Program.words self5 (program.Code.Zero ring true) degree
  let (form, self7) ←
    program.Program.source self6 ring program.Shape.Whole whole
  let v ←
    alloc.vec.Vec.push self7.plan.tests
      ({
         ring,
         form,
         rows := (some { blocks, x0, y0, masks, beta, last, cover })
       } : program.Test)
  ok { self7 with plan := { self7.plan with tests := v } }

/-- [large_engine::program::{large_engine::program::Program}::test]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.test
  (self : program.Program) (ring : base.Ring) : Result program.Program := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Wide
  if b
  then
    let b1 ← program.Program.masks_only self
    if b1
    then
      let (form, self1) ←
        program.Program.source self ring program.Shape.Whole program.SUMS
      let v ←
        alloc.vec.Vec.push self1.plan.tests ({ ring, form, rows := none } :
          program.Test)
      ok { self1 with plan := { self1.plan with tests := v } }
    else program.Program.rows self ring
  else program.Program.rows self ring

/-- [large_engine::program::{large_engine::program::Program}::uses]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.uses_loop.body
  (v : alloc.vec.Vec program.Node) (ring : base.Ring)
  (iter : core.ops.range.Range Std.Usize) (used : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done used)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq n.ring ring
    ok (cont (iter1, used || b))

/-- [large_engine::program::{large_engine::program::Program}::uses]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.uses_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (ring : base.Ring) (used : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, used1) => program.Program.uses_loop.body v ring iter1 used1)
    (iter, used)

/-- [large_engine::program::{large_engine::program::Program}::uses]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.uses
  (self : program.Program) (ring : base.Ring) : Result Bool := do
  let i := alloc.vec.Vec.len self.plan.nodes
  program.Program.uses_loop { start := 0#usize, «end» := i } self.plan.nodes
    ring false

/-- [large_engine::program::{large_engine::program::Program}::finish]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Program.finish_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some r =>
    let r1 ← Array.index_usize base.RINGS r
    let b ← program.Program.uses self r1
    if b
    then
      let r2 ← Array.index_usize base.RINGS r
      let self1 ← program.Program.test self r2
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [large_engine::program::{large_engine::program::Program}::finish]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Program.finish_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.finish_loop.body iter1 self1)
    (iter, self)

/-- [large_engine::program::{large_engine::program::Program}::finish]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Program.finish
  (self : program.Program) :
  Result (core.result.Result program.Plan seed_engine.Abort)
  := do
  if self.refused
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let b ← alloc.vec.Vec.is_empty Global self.plan.steps
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let s ← lift (Array.to_slice base.RINGS)
      let i := Slice.len s
      let self1 ←
        program.Program.finish_loop { start := 0#usize, «end» := i } self
      let b1 ← program.Program.uses self1 base.Ring.Huge
      if b1
      then
        let (form, self2) ←
          program.Program.source self1 base.Ring.Huge program.Shape.Whole
            program.SUMS
        let v ←
          alloc.vec.Vec.push self2.plan.tests
            ({ ring := base.Ring.Huge, form, rows := none } : program.Test)
        ok (core.result.Result.Ok { self2.plan with tests := v })
      else ok (core.result.Result.Ok self1.plan)

/-- [large_engine::program::deals]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.deals
  (terms : points.Terms) (run1 : Std.Usize) (i : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let i1 ← j + terms.n
  let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize run1 1#usize
  let i3 ← i / i2
  let i4 ← terms.f + 1#usize
  let i5 ← i3 * i4
  let i6 ← i5 % terms.n
  let i7 ← i1 - i6
  let i8 ← i7 % terms.n
  ok (i8 <= terms.f)

/-- [large_engine::program::{large_engine::program::Plan}::terms]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.impl.terms (self : program.Plan) : Result points.Terms := do
  ok self.terms

/-- [large_engine::program::{large_engine::program::Plan}::levels]: loop body 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.large_engine.program.Plan.levels_loop.body
  (v : alloc.vec.Vec program.Test) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v i
    match t.rows with
    | none => ok (cont (iter1, out))
    | some rows =>
      let i1 := alloc.vec.Vec.len rows.blocks
      let out1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize out i1
      ok (cont (iter1, out1))

/-- [large_engine::program::{large_engine::program::Plan}::levels]: loop 0:
    Source: 'large-engine/src/program.rs' -/
@[rust_loop]
def _root_.large_engine.program.Plan.levels_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Test)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.Plan.levels_loop.body v iter1 out1)
    (iter, out)

/-- [large_engine::program::{large_engine::program::Plan}::levels]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.levels (self : program.Plan) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.tests
  program.Plan.levels_loop { start := 0#usize, «end» := i } self.tests 0#usize

/-- [large_engine::program::{large_engine::program::Plan}::rounds]:
    Source: 'large-engine/src/program.rs' -/
def _root_.large_engine.program.Plan.rounds (self : program.Plan) : Result Std.Usize := do
  let i ← self.last + 1#usize
  let i1 ← program.Plan.levels self
  let i2 ← i + i1
  i2 + 4#usize

end large_engine
