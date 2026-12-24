-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::error::due]:
    Source: 'moulin/mpc/src/error.rs' -/
def _root_.moulin_mpc.error.due
  {T : Type} (value : Option T) :
  Result (core.result.Result T error.Abort)
  := do
  match value with
  | none => ok (core.result.Result.Err error.Abort.OutOfTurn)
  | some value1 => ok (core.result.Result.Ok value1)

/-- [moulin_mpc::error::check]:
    Source: 'moulin/mpc/src/error.rs' -/
def _root_.moulin_mpc.error.check
  (abort : error.Abort) (holds : Bool) :
  Result (core.result.Result Unit error.Abort)
  := do
  let b ← ct.open core.core.marker.CopyBool holds
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err abort)

/-- [moulin_mpc::channel::same]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [moulin_mpc::channel::same]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => channel.same_loop.body a b iter1 differ1)
    (iter, differ)

/-- [moulin_mpc::channel::same]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let differ ← channel.same_loop { start := 0#usize, «end» := i2 } a b 0#u8
    let i3 ← core.hint.black_box differ
    ct.open core.core.marker.CopyBool (i3 = 0#u8)

/-- [moulin_mpc::error::{impl core::clone::Clone for moulin_mpc::error::Abort}::clone]:
    Source: 'moulin/mpc/src/error.rs' -/
def _root_.moulin_mpc.error.Abort.Insts.CoreCloneClone.clone
  (self : error.Abort) : Result error.Abort := do
  ok self

/-- Trait implementation: [moulin_mpc::error::{impl core::clone::Clone for moulin_mpc::error::Abort}]
    Source: 'moulin/mpc/src/error.rs' -/
@[reducible]
def _root_.moulin_mpc.error.Abort.Insts.CoreCloneClone : core.clone.Clone error.Abort := {
  clone := error.Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::error::{impl core::marker::Copy for moulin_mpc::error::Abort}]
    Source: 'moulin/mpc/src/error.rs' -/
@[reducible]
def _root_.moulin_mpc.error.Abort.Insts.CoreMarkerCopy : core.marker.Copy error.Abort := {
  cloneInst := error.Abort.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::error::{impl core::marker::StructuralPartialEq for moulin_mpc::error::Abort}]
    Source: 'moulin/mpc/src/error.rs' -/
@[reducible]
def _root_.moulin_mpc.error.Abort.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq error.Abort := {
}

/-- [moulin_mpc::error::{impl core::cmp::PartialEq<moulin_mpc::error::Abort> for moulin_mpc::error::Abort}::eq]:
    Source: 'moulin/mpc/src/error.rs' -/
def _root_.moulin_mpc.error.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : error.Abort) (other : error.Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_mpc::error::{impl core::cmp::PartialEq<moulin_mpc::error::Abort> for moulin_mpc::error::Abort}]
    Source: 'moulin/mpc/src/error.rs' -/
@[reducible]
impl_def error.Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq
  error.Abort error.Abort := {
  eq := error.Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default
    error.Abort.Insts.CoreCmpPartialEqAbort
}

/-- [moulin_mpc::error::{impl core::cmp::Eq for moulin_mpc::error::Abort}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/error.rs' -/
def _root_.moulin_mpc.error.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : error.Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::error::{impl core::cmp::Eq for moulin_mpc::error::Abort}]
    Source: 'moulin/mpc/src/error.rs' -/
@[reducible]
def _root_.moulin_mpc.error.Abort.Insts.CoreCmpEq : core.cmp.Eq error.Abort := {
  partialEqInst := error.Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := error.Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_mpc::error::{moulin_mpc::error::Abort}::by_chance]:
    Source: 'moulin/mpc/src/error.rs' -/
def _root_.moulin_mpc.error.Abort.by_chance (self : error.Abort) : Result Bool := do
  match self with
  | error.Abort.Task => ok false
  | error.Abort.OwnEntry => ok false
  | error.Abort.Form => ok false
  | error.Abort.Echo => ok false
  | error.Abort.Opening => ok false
  | error.Abort.MacCheck => ok false
  | error.Abort.OpenedValue => ok false
  | error.Abort.FewCandidates => ok true
  | error.Abort.KemKey => ok false
  | error.Abort.DegreeModP => ok false
  | error.Abort.KeyRefused => ok true
  | error.Abort.DegreeModQ => ok false
  | error.Abort.Request => ok false
  | error.Abort.JointKey => ok false
  | error.Abort.Projection => ok false
  | error.Abort.Response => ok false
  | error.Abort.Claim => ok false
  | error.Abort.Link => ok false
  | error.Abort.Openings => ok false
  | error.Abort.OwnTerms => ok true
  | error.Abort.OwnProjection => ok true
  | error.Abort.OwnResponse => ok true
  | error.Abort.Draw => ok false
  | error.Abort.Message => ok false
  | error.Abort.OutOfTurn => ok false

end moulin_mpc
