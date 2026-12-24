-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.RingResidues
import Rust.MoulinMPC.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- Trait implementation: [moulin_mpc::engine::{impl moulin_mpc::engine::sealed::Sealed for moulin_mpc::engine::lattice::Lattice}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.lattice.Lattice.Insts.Moulin_mpcEngineSealedSealed :
  engine.sealed.Sealed engine.lattice.Lattice := {
}

/-- [moulin_mpc::engine::products_field]: loop body 0:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.products_field_loop.body
  (layout1 : layout.Layout) (parties1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some place =>
    let i ← layout.Layout.held_count layout1 place parties1
    let held1 ← alloc.vec.Vec.push held i
    ok (cont (iter1, held1))

/-- [moulin_mpc::engine::products_field]: loop 0:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.products_field_loop
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (parties1 : Std.Usize) (held : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, held1) => engine.products_field_loop.body layout1 parties1
      iter1 held1)
    (iter, held)

/-- [moulin_mpc::engine::products_field]:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
def _root_.moulin_mpc.engine.products_field
  (layout1 : layout.Layout) (parties1 : Std.Usize)
  (form : moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let held ←
    engine.products_field_loop { start := 0#usize, «end» := parties1 } layout1
      parties1 (alloc.vec.Vec.new Std.Usize)
  let i ← layout.Layout.impl.pairs layout1
  let i1 ← ring.N * i
  let i2 ← layout.Layout.shown_count layout1
  wire.Field.products { form with count := i1 } i2 held

/-- [moulin_mpc::engine::{impl core::clone::Clone for moulin_mpc::engine::Step}::clone]:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
def _root_.moulin_mpc.engine.Step.Insts.CoreCloneClone.clone
  (self : engine.Step) : Result engine.Step := do
  ok self

/-- Trait implementation: [moulin_mpc::engine::{impl core::clone::Clone for moulin_mpc::engine::Step}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.Step.Insts.CoreCloneClone : core.clone.Clone engine.Step := {
  clone := engine.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::engine::{impl core::marker::Copy for moulin_mpc::engine::Step}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.Step.Insts.CoreMarkerCopy : core.marker.Copy engine.Step := {
  cloneInst := engine.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::engine::{impl core::marker::StructuralPartialEq for moulin_mpc::engine::Step}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq engine.Step := {
}

/-- [moulin_mpc::engine::{impl core::cmp::PartialEq<moulin_mpc::engine::Step> for moulin_mpc::engine::Step}::eq]:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
def _root_.moulin_mpc.engine.Step.Insts.CoreCmpPartialEqStep.eq
  (self : engine.Step) (other : engine.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_mpc::engine::{impl core::cmp::PartialEq<moulin_mpc::engine::Step> for moulin_mpc::engine::Step}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
impl_def engine.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq
  engine.Step engine.Step := {
  eq := engine.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    engine.Step.Insts.CoreCmpPartialEqStep
}

/-- [moulin_mpc::engine::{impl core::cmp::Eq for moulin_mpc::engine::Step}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
def _root_.moulin_mpc.engine.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : engine.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::engine::{impl core::cmp::Eq for moulin_mpc::engine::Step}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.Step.Insts.CoreCmpEq : core.cmp.Eq engine.Step := {
  partialEqInst := engine.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := engine.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_mpc::engine::{impl core::clone::Clone for moulin_mpc::engine::Setting}::clone]:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
def _root_.moulin_mpc.engine.Setting.Insts.CoreCloneClone.clone
  (self : engine.Setting) : Result engine.Setting := do
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      64#usize core.clone.CloneU8) self.seed
  let l ← layout.Layout.Insts.CoreCloneClone.clone self.layout
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.parties
  let i ← lift (core.clone.impls.CloneUsize.clone self.place)
  ok { seed := o, layout := l, parties := v, place := i }

/-- Trait implementation: [moulin_mpc::engine::{impl core::clone::Clone for moulin_mpc::engine::Setting}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.Setting.Insts.CoreCloneClone : core.clone.Clone engine.Setting := {
  clone := engine.Setting.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::engine::{moulin_mpc::engine::KeyPad}::zero]:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
def _root_.moulin_mpc.engine.KeyPad.zero : Result engine.KeyPad := do
  let r ← ring.residues.Residues.zero ring.prime.Modulus.Q2 ring.N
  ok r

/-- [moulin_mpc::engine::{moulin_mpc::engine::KeyPad}::add]: loop body 1:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.KeyPad.add_loop0_loop0.body
  (negated : Bool) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (Slice Std.U64)) (moulin_core.hash.Stream ×
    (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, row))
  | some i =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (x, stream1) ← ring.prime.Prime.draw p stream
    let i1 ←
      if negated
      then
        do
        let a1 ← ring.prime.PRIMES
        let p1 ← Array.index_usize a1 g
        let i2 ← Slice.index_usize row i
        ring.prime.Prime.sub p1 i2 x
      else
        do
        let a1 ← ring.prime.PRIMES
        let p1 ← Array.index_usize a1 g
        let i2 ← Slice.index_usize row i
        ring.prime.Prime.add p1 i2 x
    let s ← Slice.update row i i1
    ok (cont (iter1, stream1, s))

/-- [moulin_mpc::engine::{moulin_mpc::engine::KeyPad}::add]: loop 1:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.KeyPad.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (negated : Bool) (g : Std.Usize) (row : Slice Std.U64) :
  Result (moulin_core.hash.Stream × (Slice Std.U64))
  := do
  loop
    (fun (iter1, stream1, row1) => engine.KeyPad.add_loop0_loop0.body negated g
      iter1 stream1 row1)
    (iter, stream, row)

/-- [moulin_mpc::engine::{moulin_mpc::engine::KeyPad}::add]: loop body 0:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.KeyPad.add_loop0.body
  (negated : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : engine.KeyPad) (stream : moulin_core.hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.KeyPad ×
    moulin_core.hash.Stream) (engine.KeyPad × moulin_core.hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, stream))
  | some g =>
    let (row, row_mut_back) ← ring.residues.Residues.row_mut self g
    let (stream1, row1) ←
      engine.KeyPad.add_loop0_loop0 { start := 0#usize, «end» := ring.N }
        stream negated g row
    let r := row_mut_back row1
    ok (cont (iter1, r, stream1))

/-- [moulin_mpc::engine::{moulin_mpc::engine::KeyPad}::add]: loop 0:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.KeyPad.add_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.KeyPad)
  (stream : moulin_core.hash.Stream) (negated : Bool) :
  Result (engine.KeyPad × moulin_core.hash.Stream)
  := do
  loop
    (fun (iter1, self1, stream1) => engine.KeyPad.add_loop0.body negated iter1
      self1 stream1)
    (iter, self, stream)

/-- [moulin_mpc::engine::{moulin_mpc::engine::KeyPad}::add]:
    Source: 'moulin/mpc/src/engine/mod.rs' -/
def _root_.moulin_mpc.engine.KeyPad.add
  (self : engine.KeyPad) (stream : moulin_core.hash.Stream) (negated : Bool) :
  Result (engine.KeyPad × moulin_core.hash.Stream)
  := do
  let i ← ring.prime.Modulus.first ring.prime.Modulus.Q2
  let i1 ← ring.prime.Modulus.end ring.prime.Modulus.Q2
  engine.KeyPad.add_loop0 { start := i, «end» := i1 } self stream negated

end moulin_mpc
