-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
import Rust.Chain.Funs.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::vote::start]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.start
  (kind : Std.U8) (number : Std.U64) : Result (alloc.vec.Vec Std.U8) := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) kind
  bytes.put_u64 out number

/-- [chain_core::vote::on_proposal]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.on_proposal
  (kind : Std.U8) (proposal : vote.Proposal) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← vote.start kind proposal.epoch
  let out1 ← bytes.put_u64 out proposal.view
  let out2 ← bytes.put_u64 out1 proposal.parent
  let s := alloc.vec.Vec.deref proposal.payload
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s

/-- [chain_core::vote::FINALIZE]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.FINALIZE : Std.U8 := 2#u8

/-- [chain_core::vote::NULLIFY]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.NULLIFY : Std.U8 := 1#u8

/-- [chain_core::vote::NOTARIZE]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.NOTARIZE : Std.U8 := 0#u8

/-- [chain_core::vote::body]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.body (subject : vote.Subject) : Result (alloc.vec.Vec Std.U8) := do
  match subject with
  | vote.Subject.Notarize proposal => vote.on_proposal vote.NOTARIZE proposal
  | vote.Subject.Nullify epoch view =>
    let out ← vote.start vote.NULLIFY epoch
    bytes.put_u64 out view
  | vote.Subject.Finalize proposal => vote.on_proposal vote.FINALIZE proposal

/-- [chain_core::vote::PREFIX]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible]
def _root_.chain_core.vote.PREFIX : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 108#u8,
      105#u8, 115#u8, 116#u8, 115#u8
      ])

/-- [chain_core::vote::message]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.message
  (domain : Array Std.U8 48#usize) (index : Std.Usize) (body : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) vote.PREFIX
  let s ← lift (Array.to_slice domain)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i ← lift (UScalar.cast .U32 index)
  let i1 ← i >>> 24#i32
  let i2 ← lift (UScalar.cast .U8 i1)
  let out2 ← alloc.vec.Vec.push out1 i2
  let i3 ← i >>> 16#i32
  let i4 ← lift (UScalar.cast .U8 i3)
  let out3 ← alloc.vec.Vec.push out2 i4
  let i5 ← i >>> 8#i32
  let i6 ← lift (UScalar.cast .U8 i5)
  let out4 ← alloc.vec.Vec.push out3 i6
  let i7 ← lift (UScalar.cast .U8 i)
  let out5 ← alloc.vec.Vec.push out4 i7
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 body

/-- [chain_core::vote::ATTEST]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.ATTEST : Std.U8 := 3#u8

/-- [chain_core::vote::attestation]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.attestation
  (height : Std.U64) (header1 : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← vote.start vote.ATTEST height
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out header1

/-- [chain_core::vote::ITEM]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.ITEM : Std.U8 := 4#u8

/-- [chain_core::vote::POST]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.POST : Std.U8 := 5#u8

/-- [chain_core::vote::CHANGE]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.CHANGE : Std.U8 := 6#u8

/-- [chain_core::vote::READY]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.READY : Std.U8 := 7#u8

/-- [chain_core::vote::VOUCH]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.VOUCH : Std.U8 := 8#u8

/-- [chain_core::vote::ENDORSE]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.ENDORSE : Std.U8 := 9#u8

/-- [chain_core::vote::ENROL]
    Source: 'core/src/vote.rs' -/
@[global_simps, irreducible] def _root_.chain_core.vote.ENROL : Std.U8 := 10#u8

/-- [chain_core::vote::{impl core::clone::Clone for chain_core::vote::Proposal}::clone]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.Proposal.Insts.CoreCloneClone.clone
  (self : vote.Proposal) : Result vote.Proposal := do
  let i ← lift (core.clone.impls.CloneU64.clone self.epoch)
  let i1 ← lift (core.clone.impls.CloneU64.clone self.view)
  let i2 ← lift (core.clone.impls.CloneU64.clone self.parent)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.payload
  ok { epoch := i, view := i1, parent := i2, payload := v }

/-- Trait implementation: [chain_core::vote::{impl core::clone::Clone for chain_core::vote::Proposal}]
    Source: 'core/src/vote.rs' -/
@[reducible]
def _root_.chain_core.vote.Proposal.Insts.CoreCloneClone : core.clone.Clone vote.Proposal := {
  clone := vote.Proposal.Insts.CoreCloneClone.clone
}

/-- [chain_core::vote::{impl core::clone::Clone for chain_core::vote::Subject}::clone]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.Subject.Insts.CoreCloneClone.clone
  (self : vote.Subject) : Result vote.Subject := do
  match self with
  | vote.Subject.Notarize __self_0 =>
    let p ← vote.Proposal.Insts.CoreCloneClone.clone __self_0
    ok (vote.Subject.Notarize p)
  | vote.Subject.Nullify __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneU64.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU64.clone __self_1)
    ok (vote.Subject.Nullify i i1)
  | vote.Subject.Finalize __self_0 =>
    let p ← vote.Proposal.Insts.CoreCloneClone.clone __self_0
    ok (vote.Subject.Finalize p)

/-- Trait implementation: [chain_core::vote::{impl core::clone::Clone for chain_core::vote::Subject}]
    Source: 'core/src/vote.rs' -/
@[reducible]
def _root_.chain_core.vote.Subject.Insts.CoreCloneClone : core.clone.Clone vote.Subject := {
  clone := vote.Subject.Insts.CoreCloneClone.clone
}

/-- [chain_core::vote::item]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.item
  (height : Std.U64) (digest : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← vote.start vote.ITEM height
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out digest

/-- [chain_core::vote::post]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.post (key : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) vote.POST
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out key

/-- [chain_core::vote::change]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.change
  (change : Array Std.U8 48#usize) : Result (alloc.vec.Vec Std.U8) := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) vote.CHANGE
  let s ← lift (Array.to_slice change)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [chain_core::vote::ready]:
    Source: 'core/src/vote.rs' -/
def _root_.chain_core.vote.ready
  (change : Array Std.U8 48#usize) : Result (alloc.vec.Vec Std.U8) := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) vote.READY
  let s ← lift (Array.to_slice change)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

end chain_core
