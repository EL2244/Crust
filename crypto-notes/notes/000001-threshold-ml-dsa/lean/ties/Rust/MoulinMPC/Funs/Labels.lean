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

/-- [moulin_mpc::labels::REST]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.REST : Str := Rust.toStr "u/rest"

/-- [moulin_mpc::labels::VIEW]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.VIEW : Str := Rust.toStr "u/view"

/-- [moulin_mpc::labels::SIGN]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.SIGN : Str := Rust.toStr "u/sign"

/-- [moulin_mpc::labels::{moulin_mpc::labels::Echo}::name]:
    Source: 'moulin/mpc/src/labels.rs' -/
def _root_.moulin_mpc.labels.Echo.name (self : labels.Echo) : Result (alloc.vec.Vec Std.U8) := do
  match self with
  | labels.Echo.Toss number =>
    let i ← 48#u8 + number
    let y ←
      lift (Std.Array.to_slice
        (Array.make 6#usize [ 116#u8, 111#u8, 115#u8, 115#u8, 45#u8, i ] :
        Array Std.U8 6#usize))
    ok (alloc.slice.Slice.into_vec y)
  | labels.Echo.FinalCheck =>
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.SeedCommit =>
    let s ←
      lift (Array.to_slice
        (Array.make 11#usize [
          115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 99#u8, 111#u8, 109#u8, 109#u8,
          105#u8, 116#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.SeedOpen =>
    let s ←
      lift (Array.to_slice
        (Array.make 9#usize [
          115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 111#u8, 112#u8, 101#u8, 110#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.KeyCommit =>
    let s ←
      lift (Array.to_slice
        (Array.make 10#usize [
          107#u8, 101#u8, 121#u8, 45#u8, 99#u8, 111#u8, 109#u8, 109#u8, 105#u8,
          116#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.KeyOpen =>
    let s ←
      lift (Array.to_slice
        (Array.make 8#usize [
          107#u8, 101#u8, 121#u8, 45#u8, 111#u8, 112#u8, 101#u8, 110#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.ConvertCommit =>
    let s ←
      lift (Array.to_slice
        (Array.make 14#usize [
          99#u8, 111#u8, 110#u8, 118#u8, 101#u8, 114#u8, 116#u8, 45#u8, 99#u8,
          111#u8, 109#u8, 109#u8, 105#u8, 116#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.ConvertOpen =>
    let s ←
      lift (Array.to_slice
        (Array.make 12#usize [
          99#u8, 111#u8, 110#u8, 118#u8, 101#u8, 114#u8, 116#u8, 45#u8, 111#u8,
          112#u8, 101#u8, 110#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.LoadCommit =>
    let s ←
      lift (Array.to_slice
        (Array.make 11#usize [
          108#u8, 111#u8, 97#u8, 100#u8, 45#u8, 99#u8, 111#u8, 109#u8, 109#u8,
          105#u8, 116#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.LoadOpen =>
    let s ←
      lift (Array.to_slice
        (Array.make 9#usize [
          108#u8, 111#u8, 97#u8, 100#u8, 45#u8, 111#u8, 112#u8, 101#u8, 110#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.Weights =>
    let s ←
      lift (Array.to_slice
        (Array.make 7#usize [
          119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.Handed =>
    let s ←
      lift (Array.to_slice
        (Array.make 8#usize [
          99#u8, 114#u8, 115#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | labels.Echo.Stored =>
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_mpc::labels::ECHO]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.ECHO : Str := Rust.toStr "u/echo"

/-- [moulin_mpc::labels::SID]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.SID : Str := Rust.toStr "u/sid"

/-- [moulin_mpc::labels::ENCRYPT]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.ENCRYPT : Str := Rust.toStr "u/encrypt"

/-- [moulin_mpc::labels::CHECK]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.CHECK : Str := Rust.toStr "u/check"

/-- [moulin_mpc::labels::COMMIT]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.COMMIT : Str := Rust.toStr "u/commit"

/-- [moulin_mpc::labels::DRAW]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.DRAW : Str := Rust.toStr "u/draw"

/-- [moulin_mpc::labels::NONCE]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.NONCE : Str := Rust.toStr "u/nonce"

/-- [moulin_mpc::labels::COINS]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.COINS : Str := Rust.toStr "u/coins"

/-- [moulin_mpc::labels::CRS]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.CRS : Str := Rust.toStr "u/crs"

/-- [moulin_mpc::labels::TOSS]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.TOSS : Str := Rust.toStr "u/toss"

/-- [moulin_mpc::labels::{impl core::cmp::PartialEq<moulin_mpc::labels::Echo> for moulin_mpc::labels::Echo}::eq]:
    Source: 'moulin/mpc/src/labels.rs' -/
def _root_.moulin_mpc.labels.Echo.Insts.CoreCmpPartialEqEcho.eq
  (self : labels.Echo) (other : labels.Echo) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | labels.Echo.Toss __self_0 =>
      match other with
      | labels.Echo.Toss __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | labels.Echo.FinalCheck => ok true
      | labels.Echo.SeedCommit => ok true
      | labels.Echo.SeedOpen => ok true
      | labels.Echo.KeyCommit => ok true
      | labels.Echo.KeyOpen => ok true
      | labels.Echo.ConvertCommit => ok true
      | labels.Echo.ConvertOpen => ok true
      | labels.Echo.LoadCommit => ok true
      | labels.Echo.LoadOpen => ok true
      | labels.Echo.Weights => ok true
      | labels.Echo.Handed => ok true
      | labels.Echo.Stored => ok true
    | labels.Echo.FinalCheck => ok true
    | labels.Echo.SeedCommit => ok true
    | labels.Echo.SeedOpen => ok true
    | labels.Echo.KeyCommit => ok true
    | labels.Echo.KeyOpen => ok true
    | labels.Echo.ConvertCommit => ok true
    | labels.Echo.ConvertOpen => ok true
    | labels.Echo.LoadCommit => ok true
    | labels.Echo.LoadOpen => ok true
    | labels.Echo.Weights => ok true
    | labels.Echo.Handed => ok true
    | labels.Echo.Stored => ok true
  else ok false

/-- Trait implementation: [moulin_mpc::labels::{impl core::cmp::PartialEq<moulin_mpc::labels::Echo> for moulin_mpc::labels::Echo}]
    Source: 'moulin/mpc/src/labels.rs' -/
@[reducible]
impl_def labels.Echo.Insts.CoreCmpPartialEqEcho : core.cmp.PartialEq
  labels.Echo labels.Echo := {
  eq := labels.Echo.Insts.CoreCmpPartialEqEcho.eq
  ne := core.cmp.PartialEq.ne.trait_default
    labels.Echo.Insts.CoreCmpPartialEqEcho
}

/-- [moulin_mpc::labels::TASK]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.TASK : Str := Rust.toStr "u/task"

/-- [moulin_mpc::labels::PREP]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.PREP : Str := Rust.toStr "u/prep"

/-- [moulin_mpc::labels::REVEAL]
    Source: 'moulin/mpc/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.labels.REVEAL : Str := Rust.toStr "u/reveal"

/-- [moulin_mpc::labels::{impl core::clone::Clone for moulin_mpc::labels::Echo}::clone]:
    Source: 'moulin/mpc/src/labels.rs' -/
def _root_.moulin_mpc.labels.Echo.Insts.CoreCloneClone.clone
  (self : labels.Echo) : Result labels.Echo := do
  ok self

/-- Trait implementation: [moulin_mpc::labels::{impl core::clone::Clone for moulin_mpc::labels::Echo}]
    Source: 'moulin/mpc/src/labels.rs' -/
@[reducible]
def _root_.moulin_mpc.labels.Echo.Insts.CoreCloneClone : core.clone.Clone labels.Echo := {
  clone := labels.Echo.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::labels::{impl core::marker::Copy for moulin_mpc::labels::Echo}]
    Source: 'moulin/mpc/src/labels.rs' -/
@[reducible]
def _root_.moulin_mpc.labels.Echo.Insts.CoreMarkerCopy : core.marker.Copy labels.Echo := {
  cloneInst := labels.Echo.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::labels::{impl core::marker::StructuralPartialEq for moulin_mpc::labels::Echo}]
    Source: 'moulin/mpc/src/labels.rs' -/
@[reducible]
def _root_.moulin_mpc.labels.Echo.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq labels.Echo := {
}

/-- [moulin_mpc::labels::{impl core::cmp::Eq for moulin_mpc::labels::Echo}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/labels.rs' -/
def _root_.moulin_mpc.labels.Echo.Insts.CoreCmpEq.assert_fields_are_eq
  (self : labels.Echo) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::labels::{impl core::cmp::Eq for moulin_mpc::labels::Echo}]
    Source: 'moulin/mpc/src/labels.rs' -/
@[reducible]
def _root_.moulin_mpc.labels.Echo.Insts.CoreCmpEq : core.cmp.Eq labels.Echo := {
  partialEqInst := labels.Echo.Insts.CoreCmpPartialEqEcho
  assert_fields_are_eq := labels.Echo.Insts.CoreCmpEq.assert_fields_are_eq
}

end moulin_mpc
