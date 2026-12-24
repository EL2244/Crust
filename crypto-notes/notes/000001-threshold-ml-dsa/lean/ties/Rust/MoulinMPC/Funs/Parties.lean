-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::count]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.count (self : parties.Parties) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.signers
  i + self.new

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::places]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.places
  (self : parties.Parties) (side : parties.Side) :
  Result (core.ops.range.Range Std.Usize)
  := do
  match side with
  | parties.Side.Signers =>
    let i := alloc.vec.Vec.len self.signers
    ok { start := 0#usize, «end» := i }
  | parties.Side.New =>
    let i := alloc.vec.Vec.len self.signers
    let i1 ← parties.Parties.count self
    ok { start := i, «end» := i1 }
  | parties.Side.All =>
    let i ← parties.Parties.count self
    ok { start := 0#usize, «end» := i }

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::holds]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.holds
  (self : parties.Parties) (side : parties.Side) (place : Std.Usize) :
  Result Bool
  := do
  let places ← parties.Parties.places self side
  if places.start <= place
  then ok (place < places.end)
  else ok false

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::size]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.size
  (self : parties.Parties) (side : parties.Side) : Result Std.Usize := do
  let places ← parties.Parties.places self side
  places.end - places.start

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::others]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.others
  (self : parties.Parties) (side : parties.Side) (place : Std.Usize) :
  Result Std.Usize
  := do
  let i ← parties.Parties.size self side
  let b ← parties.Parties.holds self side place
  let i1 ← lift (UScalar.cast_fromBool .Usize b)
  i - i1

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::is_new]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.is_new
  (self : parties.Parties) (place : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.signers
  ok (place >= i)

/-- [moulin_mpc::parties::{impl core::cmp::PartialEq<moulin_mpc::parties::Side> for moulin_mpc::parties::Side}::eq]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Side.Insts.CoreCmpPartialEqSide.eq
  (self : parties.Side) (other : parties.Side) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_mpc::parties::{impl core::cmp::PartialEq<moulin_mpc::parties::Side> for moulin_mpc::parties::Side}]
    Source: 'moulin/mpc/src/parties.rs' -/
@[reducible]
impl_def parties.Side.Insts.CoreCmpPartialEqSide : core.cmp.PartialEq
  parties.Side parties.Side := {
  eq := parties.Side.Insts.CoreCmpPartialEqSide.eq
  ne := core.cmp.PartialEq.ne.trait_default
    parties.Side.Insts.CoreCmpPartialEqSide
}

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::of]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.of
  (task1 : task.Task) (new : Std.Usize) : Result parties.Parties := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 task1.signers
  ok { kind := task1.kind, signers := v, new }

/-- [moulin_mpc::parties::{impl core::clone::Clone for moulin_mpc::parties::Parties}::clone]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.Insts.CoreCloneClone.clone
  (self : parties.Parties) : Result parties.Parties := do
  let k ← task.Kind.Insts.CoreCloneClone.clone self.kind
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.signers
  let i ← lift (core.clone.impls.CloneUsize.clone self.new)
  ok { kind := k, signers := v, new := i }

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::index]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.index
  (self : parties.Parties) (place : Std.Usize) : Result Std.U8 := do
  let b ← parties.Parties.is_new self place
  if b
  then
    let i := alloc.vec.Vec.len self.signers
    let i1 ← place - i
    let i2 ← i1 + 1#usize
    ok (UScalar.cast .U8 i2)
  else
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.signers place

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::number]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.number
  (self : parties.Parties) (place : Std.Usize) : Result Std.U16 := do
  let i ← parties.Parties.index self place
  let i1 ← lift (UScalar.cast .U16 i)
  let b ← parties.Parties.is_new self place
  let i2 ← lift (UScalar.cast_fromBool .U16 b)
  let i3 ← 128#u16 * i2
  i1 + i3

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::number_bytes]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.number_bytes
  (self : parties.Parties) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← parties.Parties.number self place
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_mpc::parties::{impl core::clone::Clone for moulin_mpc::parties::Side}::clone]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Side.Insts.CoreCloneClone.clone
  (self : parties.Side) : Result parties.Side := do
  ok self

/-- Trait implementation: [moulin_mpc::parties::{impl core::clone::Clone for moulin_mpc::parties::Side}]
    Source: 'moulin/mpc/src/parties.rs' -/
@[reducible]
def _root_.moulin_mpc.parties.Side.Insts.CoreCloneClone : core.clone.Clone parties.Side := {
  clone := parties.Side.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::parties::{impl core::marker::Copy for moulin_mpc::parties::Side}]
    Source: 'moulin/mpc/src/parties.rs' -/
@[reducible]
def _root_.moulin_mpc.parties.Side.Insts.CoreMarkerCopy : core.marker.Copy parties.Side := {
  cloneInst := parties.Side.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::parties::{impl core::marker::StructuralPartialEq for moulin_mpc::parties::Side}]
    Source: 'moulin/mpc/src/parties.rs' -/
@[reducible]
def _root_.moulin_mpc.parties.Side.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq parties.Side := {
}

/-- [moulin_mpc::parties::{impl core::cmp::Eq for moulin_mpc::parties::Side}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Side.Insts.CoreCmpEq.assert_fields_are_eq
  (self : parties.Side) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::parties::{impl core::cmp::Eq for moulin_mpc::parties::Side}]
    Source: 'moulin/mpc/src/parties.rs' -/
@[reducible]
def _root_.moulin_mpc.parties.Side.Insts.CoreCmpEq : core.cmp.Eq parties.Side := {
  partialEqInst := parties.Side.Insts.CoreCmpPartialEqSide
  assert_fields_are_eq := parties.Side.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_mpc::parties::{impl core::clone::Clone for moulin_mpc::parties::Parties}]
    Source: 'moulin/mpc/src/parties.rs' -/
@[reducible]
def _root_.moulin_mpc.parties.Parties.Insts.CoreCloneClone : core.clone.Clone parties.Parties
  := {
  clone := parties.Parties.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::lagrange]: loop body 0:
    Source: 'moulin/mpc/src/parties.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.parties.Parties.lagrange_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (k : task.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (place : Std.Usize) (own : F) (iter : core.ops.range.Range Std.Usize)
  (above : F) (below : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F × F) (F × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some other =>
    if other != place
    then
      let i1 ←
        parties.Parties.index { kind := k, signers := v, new := i } other
      let i2 ← lift (UScalar.hcast .I64 i1)
      let point ← moulin_corefieldScalarInst.small i2
      let above1 ←
        moulin_corefieldScalarInst.coreopsarithMulInst.mul above point
      let t ← moulin_corefieldScalarInst.coreopsarithSubInst.sub point own
      let below1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul below t
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::lagrange]: loop 0:
    Source: 'moulin/mpc/src/parties.rs' -/
@[rust_loop]
def _root_.moulin_mpc.parties.Parties.lagrange_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (place : Std.Usize) (own : F)
  (above : F) (below : F) :
  Result (F × F)
  := do
  loop
    (fun (iter1, above1, below1) => parties.Parties.lagrange_loop.body
      moulin_corefieldScalarInst k v i place own iter1 above1 below1)
    (iter, above, below)

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::lagrange]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.lagrange
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : parties.Parties) (place : Std.Usize) :
  Result F
  := do
  let i ← parties.Parties.index self place
  let i1 ← lift (UScalar.hcast .I64 i)
  let own ← moulin_corefieldScalarInst.small i1
  let above ← moulin_corefieldScalarInst.ONE
  let below ← moulin_corefieldScalarInst.ONE
  let i2 := alloc.vec.Vec.len self.signers
  let (above1, below1) ←
    parties.Parties.lagrange_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := i2 } self.kind self.signers self.new place
      own above below
  let t ← moulin_corefieldScalarInst.inv below1
  moulin_corefieldScalarInst.coreopsarithMulInst.mul above1 t

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::makes_key]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.makes_key
  (self : parties.Parties) (place : Std.Usize) (other : Std.Usize) :
  Result Bool
  := do
  match self.kind with
  | task.Kind.KeyGen => ok true
  | task.Kind.Batch => ok false
  | task.Kind.Reshare =>
    let b ← parties.Parties.is_new self place
    if b
    then ok true
    else parties.Parties.is_new self other

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::keyed]: loop body 0:
    Source: 'moulin/mpc/src/parties.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.parties.Parties.keyed_loop.body
  (self : parties.Parties) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (keyed : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keyed)
  | some other =>
    if other != place
    then
      let b ← parties.Parties.makes_key self place other
      if b
      then
        let keyed1 ← alloc.vec.Vec.push keyed other
        ok (cont (iter1, keyed1))
      else ok (cont (iter1, keyed))
    else ok (cont (iter1, keyed))

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::keyed]: loop 0:
    Source: 'moulin/mpc/src/parties.rs' -/
@[rust_loop]
def _root_.moulin_mpc.parties.Parties.keyed_loop
  (iter : core.ops.range.Range Std.Usize) (self : parties.Parties)
  (place : Std.Usize) (keyed : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, keyed1) => parties.Parties.keyed_loop.body self place iter1
      keyed1)
    (iter, keyed)

/-- [moulin_mpc::parties::{moulin_mpc::parties::Parties}::keyed]:
    Source: 'moulin/mpc/src/parties.rs' -/
def _root_.moulin_mpc.parties.Parties.keyed
  (self : parties.Parties) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← parties.Parties.count self
  parties.Parties.keyed_loop { start := 0#usize, «end» := i } self place
    (alloc.vec.Vec.new Std.Usize)

end moulin_mpc
