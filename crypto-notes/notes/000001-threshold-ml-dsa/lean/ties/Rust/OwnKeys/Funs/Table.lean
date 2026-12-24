-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OwnKeys.Types
import Rust.OwnKeys.Ext
import Rust.OwnKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_key_timelock

variable [X : Ext]

/-- [own_key_timelock::table::KEM_BYTES]
    Source: 'own-key-timelock/src/table.rs' -/
@[global_simps, irreducible] def _root_.own_key_timelock.table.KEM_BYTES : Std.Usize := 1568#usize

/-- [own_key_timelock::table::same]: loop body 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.table.same_loop.body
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

/-- [own_key_timelock::table::same]: loop 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop]
def _root_.own_key_timelock.table.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => table.same_loop.body a b iter1 differ1)
    (iter, differ)

/-- [own_key_timelock::table::same]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let differ ← table.same_loop { start := 0#usize, «end» := i2 } a b 0#u8
    ct.open core.core.marker.CopyBool (differ = 0#u8)

/-- [own_key_timelock::table::{own_key_timelock::table::Table}::passes]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Table.passes
  (self : table.Table) (j : Std.Usize) (r : Array Std.U8 32#usize) :
  Result (Option (Array Std.U8 3168#usize))
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      table.Entry)) self.entry j
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .U64 j)
    let a ← hash.announce self.cx i r
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice val.digest)
    let b ← table.same s s1
    if b
    then
      let i1 ← lift (UScalar.cast .U64 j)
      let a1 ← hash.seed self.cx self.salt i1 r
      let (ek, dk) ← ext.keygen a1
      let s2 ← lift (Array.to_slice ek)
      let s3 ← lift (Array.to_slice val.key)
      let b1 ← table.same s2 s3
      if b1
      then ok (some dk)
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U8 3168#usize) residual

/-- [own_key_timelock::table::DK_BYTES]
    Source: 'own-key-timelock/src/table.rs' -/
@[global_simps, irreducible] def _root_.own_key_timelock.table.DK_BYTES : Std.Usize := 3168#usize

/-- [own_key_timelock::table::BATCH_CONTEXT]
    Source: 'own-key-timelock/src/table.rs' -/
@[global_simps, irreducible]
def _root_.own_key_timelock.table.BATCH_CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
      105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 98#u8,
      97#u8, 116#u8, 99#u8, 104#u8
      ])

/-- [own_key_timelock::table::STACK]
    Source: 'own-key-timelock/src/table.rs' -/
@[global_simps, irreducible]
def _root_.own_key_timelock.table.STACK : Result Std.Usize := 128#usize * 1024#usize

/-- [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Rule}::clone]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Rule.Insts.CoreCloneClone.clone
  (self : table.Rule) : Result table.Rule := do
  ok self

/-- Trait implementation: [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Rule}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Rule.Insts.CoreCloneClone : core.clone.Clone table.Rule := {
  clone := table.Rule.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::table::{impl core::marker::Copy for own_key_timelock::table::Rule}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Rule.Insts.CoreMarkerCopy : core.marker.Copy table.Rule := {
  cloneInst := table.Rule.Insts.CoreCloneClone
}

/-- [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Rule}::fmt]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Rule.Insts.CoreFmtDebug.fmt
  (self : table.Rule) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | table.Rule.InView => core.fmt.Formatter.write_str f (Rust.toStr "InView")
  | table.Rule.Late => core.fmt.Formatter.write_str f (Rust.toStr "Late")

/-- Trait implementation: [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Rule}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Rule.Insts.CoreFmtDebug : core.fmt.Debug table.Rule := {
  fmt := table.Rule.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [own_key_timelock::table::{impl core::marker::StructuralPartialEq for own_key_timelock::table::Rule}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Rule.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq table.Rule := {
}

/-- [own_key_timelock::table::{impl core::cmp::PartialEq<own_key_timelock::table::Rule> for own_key_timelock::table::Rule}::eq]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Rule.Insts.CoreCmpPartialEqRule.eq
  (self : table.Rule) (other : table.Rule) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [own_key_timelock::table::{impl core::cmp::PartialEq<own_key_timelock::table::Rule> for own_key_timelock::table::Rule}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Rule.Insts.CoreCmpPartialEqRule : core.cmp.PartialEq table.Rule
  table.Rule := {
  eq := table.Rule.Insts.CoreCmpPartialEqRule.eq
}

/-- [own_key_timelock::table::{impl core::cmp::Eq for own_key_timelock::table::Rule}::assert_fields_are_eq]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Rule.Insts.CoreCmpEq.assert_fields_are_eq
  (self : table.Rule) : Result Unit := do
  ok ()

/-- Trait implementation: [own_key_timelock::table::{impl core::cmp::Eq for own_key_timelock::table::Rule}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Rule.Insts.CoreCmpEq : core.cmp.Eq table.Rule := {
  partialEqInst := table.Rule.Insts.CoreCmpPartialEqRule
  assert_fields_are_eq := table.Rule.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Vote}::clone]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Vote.Insts.CoreCloneClone.clone
  (self : table.Vote) : Result table.Vote := do
  ok self

/-- Trait implementation: [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Vote}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Vote.Insts.CoreCloneClone : core.clone.Clone table.Vote := {
  clone := table.Vote.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::table::{impl core::marker::Copy for own_key_timelock::table::Vote}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Vote.Insts.CoreMarkerCopy : core.marker.Copy table.Vote := {
  cloneInst := table.Vote.Insts.CoreCloneClone
}

/-- [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Vote}::fmt]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Vote.Insts.CoreFmtDebug.fmt
  (self : table.Vote) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | table.Vote.Notarize => core.fmt.Formatter.write_str f (Rust.toStr "Notarize")
  | table.Vote.Nullify => core.fmt.Formatter.write_str f (Rust.toStr "Nullify")
  | table.Vote.Finalize => core.fmt.Formatter.write_str f (Rust.toStr "Finalize")

/-- Trait implementation: [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Vote}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Vote.Insts.CoreFmtDebug : core.fmt.Debug table.Vote := {
  fmt := table.Vote.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [own_key_timelock::table::{impl core::marker::StructuralPartialEq for own_key_timelock::table::Vote}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Vote.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq table.Vote := {
}

/-- [own_key_timelock::table::{impl core::cmp::PartialEq<own_key_timelock::table::Vote> for own_key_timelock::table::Vote}::eq]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Vote.Insts.CoreCmpPartialEqVote.eq
  (self : table.Vote) (other : table.Vote) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [own_key_timelock::table::{impl core::cmp::PartialEq<own_key_timelock::table::Vote> for own_key_timelock::table::Vote}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Vote.Insts.CoreCmpPartialEqVote : core.cmp.PartialEq table.Vote
  table.Vote := {
  eq := table.Vote.Insts.CoreCmpPartialEqVote.eq
}

/-- [own_key_timelock::table::{impl core::cmp::Eq for own_key_timelock::table::Vote}::assert_fields_are_eq]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Vote.Insts.CoreCmpEq.assert_fields_are_eq
  (self : table.Vote) : Result Unit := do
  ok ()

/-- Trait implementation: [own_key_timelock::table::{impl core::cmp::Eq for own_key_timelock::table::Vote}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Vote.Insts.CoreCmpEq : core.cmp.Eq table.Vote := {
  partialEqInst := table.Vote.Insts.CoreCmpPartialEqVote
  assert_fields_are_eq := table.Vote.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [own_key_timelock::table::carried]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.carried
  (rule : table.Rule) (vote : table.Vote) (view : Std.U64) :
  Result (Option Std.U64)
  := do
  let b ← table.Rule.Insts.CoreCmpPartialEqRule.eq rule table.Rule.InView
  if b
  then ok (some view)
  else
    let b1 ← table.Vote.Insts.CoreCmpPartialEqVote.eq vote table.Vote.Finalize
    if b1
    then ok (some view)
    else if view > 1#u64
         then let i ← view - 1#u64
              ok (some i)
         else ok none

/-- [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Epoch}::clone]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Epoch.Insts.CoreCloneClone.clone
  (self : table.Epoch) : Result table.Epoch := do
  ok self

/-- Trait implementation: [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Epoch}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Epoch.Insts.CoreCloneClone : core.clone.Clone table.Epoch := {
  clone := table.Epoch.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::table::{impl core::marker::Copy for own_key_timelock::table::Epoch}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Epoch.Insts.CoreMarkerCopy : core.marker.Copy table.Epoch := {
  cloneInst := table.Epoch.Insts.CoreCloneClone
}

/-- [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Epoch}::fmt]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Epoch.Insts.CoreFmtDebug.fmt
  (self : table.Epoch) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 32#usize core.fmt.DebugU8) self.chain
  let dyn1 := Dyn.mk _ core.fmt.DebugU64 self.number
  let dyn2 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 64#usize core.fmt.DebugU8)
      self.committee
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.n
  let dyn4 :=
    Dyn.mk _ (core.fmt.DebugShared table.Rule.Insts.CoreFmtDebug) self.rule
  core.fmt.Formatter.debug_struct_field5_finish f (Rust.toStr "Epoch") (Rust.toStr
    "chain") dyn (Rust.toStr "number") dyn1 (Rust.toStr "committee") dyn2 (Rust.toStr "n")
    dyn3 (Rust.toStr "rule") dyn4

/-- Trait implementation: [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Epoch}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Epoch.Insts.CoreFmtDebug : core.fmt.Debug table.Epoch := {
  fmt := table.Epoch.Insts.CoreFmtDebug.fmt
}

/-- [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Entry}::clone]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Entry.Insts.CoreCloneClone.clone
  (self : table.Entry) : Result table.Entry := do
  ok self

/-- Trait implementation: [own_key_timelock::table::{impl core::clone::Clone for own_key_timelock::table::Entry}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Entry.Insts.CoreCloneClone : core.clone.Clone table.Entry := {
  clone := table.Entry.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::table::{impl core::marker::Copy for own_key_timelock::table::Entry}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Entry.Insts.CoreMarkerCopy : core.marker.Copy table.Entry := {
  cloneInst := table.Entry.Insts.CoreCloneClone
}

/-- [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Entry}::fmt]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Entry.Insts.CoreFmtDebug.fmt
  (self : table.Entry) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 1568#usize core.fmt.DebugU8) self.key
  let dyn1 :=
    Dyn.mk _ (core.fmt.DebugShared (Array.Insts.CoreFmtDebug 32#usize
      core.fmt.DebugU8)) self.digest
  core.fmt.Formatter.debug_struct_field2_finish f (Rust.toStr "Entry") (Rust.toStr "key")
    dyn (Rust.toStr "digest") dyn1

/-- Trait implementation: [own_key_timelock::table::{impl core::fmt::Debug for own_key_timelock::table::Entry}]
    Source: 'own-key-timelock/src/table.rs' -/
@[reducible]
def _root_.own_key_timelock.table.Entry.Insts.CoreFmtDebug : core.fmt.Debug table.Entry := {
  fmt := table.Entry.Insts.CoreFmtDebug.fmt
}

/-- [own_key_timelock::table::increasing]: loop body 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.table.increasing_loop.body
  (views : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (rises : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rises)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Slice.index_usize views i1
    let i3 ← Slice.index_usize views i
    if i2 >= i3
    then ok (cont (iter1, false))
    else ok (cont (iter1, rises))

/-- [own_key_timelock::table::increasing]: loop 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop]
def _root_.own_key_timelock.table.increasing_loop
  (iter : core.ops.range.Range Std.Usize) (views : Slice Std.U64)
  (rises : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, rises1) => table.increasing_loop.body views iter1 rises1)
    (iter, rises)

/-- [own_key_timelock::table::increasing]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.increasing (views : Slice Std.U64) : Result Bool := do
  let count := Slice.len views
  table.increasing_loop { start := 1#usize, «end» := count } views (count >
    0#usize)

/-- [own_key_timelock::table::{own_key_timelock::table::Epoch}::encode]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Epoch.encode
  (self : table.Epoch) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.chain)
  let out ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) s
  let a ← lift (core.num.U64.to_le_bytes self.number)
  let s1 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ← lift (Array.to_slice self.committee)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let i ← lift (UScalar.cast .U64 self.n)
  let a1 ← lift (core.num.U64.to_le_bytes i)
  let s3 ← lift (Array.to_slice a1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
  let b ← table.Rule.Insts.CoreCmpPartialEqRule.eq self.rule table.Rule.Late
  if b
  then alloc.vec.Vec.push out3 1#u8
  else alloc.vec.Vec.push out3 0#u8

/-- [own_key_timelock::table::{own_key_timelock::table::Epoch}::context]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Epoch.context
  (self : table.Epoch) (view : Std.U64) : Result (Array Std.U8 64#usize) := do
  let v ← table.Epoch.encode self
  let s := alloc.vec.Vec.deref v
  hash.context s view

/-- [own_key_timelock::table::{own_key_timelock::table::Epoch}::batch]: loop body 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.table.Epoch.batch_loop.body
  (views : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize views i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [own_key_timelock::table::{own_key_timelock::table::Epoch}::batch]: loop 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop]
def _root_.own_key_timelock.table.Epoch.batch_loop
  (iter : core.ops.range.Range Std.Usize) (views : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => table.Epoch.batch_loop.body views iter1 out1)
    (iter, out)

/-- [own_key_timelock::table::{own_key_timelock::table::Epoch}::batch]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Epoch.batch
  (self : table.Epoch) (j : Std.Usize) (views : Slice Std.U64)
  (salt : Option (Array Std.U8 32#usize)) (items : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let b := core.option.Option.is_some salt
  let size ← if b
             then ok table.KEM_BYTES
             else ok 32#usize
  let i := Slice.len items
  let count ← i / size
  let b1 ← table.increasing views
  if b1
  then
    let i1 := Slice.len views
    if count != i1
    then ok none
    else
      let i2 ← count * size
      let i3 := Slice.len items
      if i2 != i3
      then ok none
      else
        let out ← table.Epoch.encode self
        let i4 ← lift (UScalar.cast .U64 j)
        let a ← lift (core.num.U64.to_le_bytes i4)
        let s ← lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        let out2 ←
          match salt with
          | none => alloc.vec.Vec.push out1 0#u8
          | some salt1 =>
            do
            let out3 ← alloc.vec.Vec.push out1 1#u8
            let s1 ← lift (Array.to_slice salt1)
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1
        let i5 := Slice.len views
        let i6 ← lift (UScalar.cast .U64 i5)
        let a1 ← lift (core.num.U64.to_le_bytes i6)
        let s1 ← lift (Array.to_slice a1)
        let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
        let i7 := Slice.len views
        let out4 ←
          table.Epoch.batch_loop { start := 0#usize, «end» := i7 } views out3
        let out5 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 items
        let s2 := alloc.vec.Vec.deref out5
        let a2 ← hash.batch s2
        ok (some a2)
  else ok none

/-- [own_key_timelock::table::release]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.release
  (root : Array Std.U8 32#usize) (cx : Array Std.U8 64#usize) (j : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← lift (UScalar.cast .U64 j)
  hash.release root cx i

/-- [own_key_timelock::table::digest_of]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.digest_of
  (cx : Array Std.U8 64#usize) (j : Std.Usize) (r : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← lift (UScalar.cast .U64 j)
  let a ← hash.announce cx i r
  ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a

/-- [own_key_timelock::table::make_key]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.make_key
  (cx : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize) (j : Std.Usize)
  (r : Array Std.U8 32#usize) :
  Result (Array Std.U8 1568#usize)
  := do
  let i ← lift (UScalar.cast .U64 j)
  let seed ← hash.seed cx salt i r
  let ek ← ext.public_key seed
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) seed
  ct.open (Array.Insts.CoreMarkerCopy 1568#usize core.marker.CopyU8) ek

/-- [own_key_timelock::table::key_of]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.key_of
  (cx : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize) (j : Std.Usize)
  (r : Array Std.U8 32#usize) :
  Result (Array Std.U8 1568#usize)
  := do
  table.make_key cx salt j r

/-- [own_key_timelock::table::valid]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.valid (e : Option table.Entry) : Result Bool := do
  match e with
  | none => ok false
  | some e1 => ext.valid_key e1.key

/-- [own_key_timelock::table::keyed]: loop body 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.table.keyed_loop.body
  (announced : Slice (Option table.Entry)) (cap : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec (Option table.Entry)) (slots : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option table.Entry)) × Std.Usize) ((alloc.vec.Vec (Option table.Entry)) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entry, slots))
  | some j =>
    let keep : Bool ←
      if slots < cap
      then do
           let o1 ← Slice.index_usize announced j
           table.valid o1
      else ok false
    if keep
    then
      let o1 ← Slice.index_usize announced j
      let entry1 ← alloc.vec.Vec.push entry o1
      let i ← lift (UScalar.cast_fromBool .Usize true)
      let slots1 ← slots + i
      ok (cont (iter1, entry1, slots1))
    else
      let entry1 ← alloc.vec.Vec.push entry none
      let i ← lift (UScalar.cast_fromBool .Usize false)
      let slots1 ← slots + i
      ok (cont (iter1, entry1, slots1))

/-- [own_key_timelock::table::keyed]: loop 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop]
def _root_.own_key_timelock.table.keyed_loop
  (iter : core.ops.range.Range Std.Usize)
  (announced : Slice (Option table.Entry)) (cap : Std.Usize)
  (entry : alloc.vec.Vec (Option table.Entry)) (slots : Std.Usize) :
  Result ((alloc.vec.Vec (Option table.Entry)) × Std.Usize)
  := do
  loop
    (fun (iter1, entry1, slots1) => table.keyed_loop.body announced cap iter1
      entry1 slots1)
    (iter, entry, slots)

/-- [own_key_timelock::table::keyed]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.keyed
  (announced : Slice (Option table.Entry)) (cap : Std.Usize) :
  Result ((alloc.vec.Vec (Option table.Entry)) × Std.Usize)
  := do
  let i := Slice.len announced
  let entry := alloc.vec.Vec.with_capacity (Option table.Entry) i
  let i1 := Slice.len announced
  table.keyed_loop { start := 0#usize, «end» := i1 } announced cap entry
    0#usize

/-- [own_key_timelock::table::push_entry]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.push_entry
  (out : alloc.vec.Vec Std.U8) (e : Option table.Entry) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match e with
  | none => alloc.vec.Vec.push out 0#u8
  | some e1 =>
    let out1 ← alloc.vec.Vec.push out 1#u8
    let s ← lift (Array.to_slice e1.key)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    let s1 ← lift (Array.to_slice e1.digest)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1

/-- [own_key_timelock::table::table_digest]: loop body 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.table.table_digest_loop.body
  (entry : Slice (Option table.Entry)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← Slice.index_usize entry j
    let out1 ← table.push_entry out o1
    ok (cont (iter1, out1))

/-- [own_key_timelock::table::table_digest]: loop 0:
    Source: 'own-key-timelock/src/table.rs' -/
@[rust_loop]
def _root_.own_key_timelock.table.table_digest_loop
  (iter : core.ops.range.Range Std.Usize) (entry : Slice (Option table.Entry))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => table.table_digest_loop.body entry iter1 out1)
    (iter, out)

/-- [own_key_timelock::table::table_digest]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.table_digest
  (cx : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize)
  (entry : Slice (Option table.Entry)) (t : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice cx)
  let out ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) s
  let s1 ← lift (Array.to_slice salt)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i ← lift (UScalar.cast .U8 t)
  let out2 ← alloc.vec.Vec.push out1 i
  let i1 := Slice.len entry
  let out3 ←
    table.table_digest_loop { start := 0#usize, «end» := i1 } entry out2
  let s2 := alloc.vec.Vec.deref out3
  hash.table s2

/-- [own_key_timelock::table::{own_key_timelock::table::Table}::for_rule]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Table.for_rule
  (epoch : table.Epoch) (view : Std.U64) (salt : Array Std.U8 32#usize)
  (announced : Slice (Option table.Entry)) :
  Result (Option table.Table)
  := do
  let n := Slice.len announced
  if n != epoch.n
  then ok none
  else
    if n < 4#usize
    then ok none
    else
      if n > 128#usize
      then ok none
      else
        let i ← n - 1#usize
        let f ← i / 3#usize
        let late ←
          table.Rule.Insts.CoreCmpPartialEqRule.eq epoch.rule table.Rule.Late
        let n1 ← if late
                 then do
                      let i1 ← 2#usize * f
                      i1 + 1#usize
                 else ok n
        let (entry, slots) ← table.keyed announced n1
        let i1 ← 2#usize * f
        let i2 ← i1 + 1#usize
        if slots < i2
        then ok none
        else
          let t ← if late
                  then f + 1#usize
                  else slots - f
          let cx ← table.Epoch.context epoch view
          let s := alloc.vec.Vec.deref entry
          let d ← table.table_digest cx salt s t
          ok (some { cx, salt, entry, slots, t, d })

/-- [own_key_timelock::table::{own_key_timelock::table::Table}::digest]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Table.digest
  (self : table.Table) : Result (Array Std.U8 64#usize) := do
  ok self.d

/-- [own_key_timelock::table::{own_key_timelock::table::Table}::slots]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Table.impl.slots (self : table.Table) : Result Std.Usize := do
  ok self.slots

/-- [own_key_timelock::table::{own_key_timelock::table::Table}::threshold]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Table.threshold (self : table.Table) : Result Std.Usize := do
  ok self.t

/-- [own_key_timelock::table::{own_key_timelock::table::Table}::check_field]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Table.check_field
  (self : table.Table) (j : Std.Usize) (field1 : Array Std.U8 32#usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.entry
  if j >= i
  then ok false
  else
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        table.Entry)) self.entry j
    let b := core.option.Option.is_some o
    if b
    then
      let o1 ← table.Table.passes self j field1
      ok (core.option.Option.is_some o1)
    else
      let a := Array.repeat 32#usize 0#u8
      let s ← lift (Array.to_slice field1)
      let s1 ← lift (Array.to_slice a)
      table.same s s1

/-- [own_key_timelock::table::{own_key_timelock::table::Table}::field]:
    Source: 'own-key-timelock/src/table.rs' -/
def _root_.own_key_timelock.table.Table.field
  (self : table.Table) (j : Std.Usize) (r : Array Std.U8 32#usize) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let i := alloc.vec.Vec.len self.entry
  if j >= i
  then ok none
  else
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        table.Entry)) self.entry j
    let b := core.option.Option.is_none o
    if b
    then let a := Array.repeat 32#usize 0#u8
         ok (some a)
    else
      let b1 ← table.Table.check_field self j r
      if b1
      then
        let a ←
          ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) r
        ok (some a)
      else ok none

end own_key_timelock
