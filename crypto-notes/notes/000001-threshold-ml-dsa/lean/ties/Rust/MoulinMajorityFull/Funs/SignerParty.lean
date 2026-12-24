-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoreSrcArrayEquality
import Rust.MoulinMajorityFull.Funs.CoreSrcArrayMod
import Rust.MoulinMajorityFull.Funs.CoreSrcBorrow
import Rust.MoulinMajorityFull.Funs.CoreSrcTuple
import Rust.MoulinMajorityFull.Funs.Error
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.Participant
import Rust.MoulinMajorityFull.Funs.SignerValues
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Error
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.Participant
import Rust.MoulinMajorityFull.Types.SignerParty
import Rust.MoulinMajorityFull.Types.SignerValues
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signer::party::{impl core::clone::Clone for moulin_majority_full::signer::party::Run}::clone]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Run.Insts.CoreCloneClone.clone
  (self : signer.party.Run) : Result signer.party.Run := do
  ok self

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::clone::Clone for moulin_majority_full::signer::party::Run}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Run.Insts.CoreCloneClone : core.clone.Clone signer.party.Run
  := {
  clone := signer.party.Run.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::marker::Copy for moulin_majority_full::signer::party::Run}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Run.Insts.CoreMarkerCopy : core.marker.Copy signer.party.Run
  := {
  cloneInst := signer.party.Run.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::marker::StructuralPartialEq for moulin_majority_full::signer::party::Run}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Run.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq signer.party.Run := {
}

/-- [moulin_majority_full::signer::party::{impl core::cmp::PartialEq<moulin_majority_full::signer::party::Run> for moulin_majority_full::signer::party::Run}::eq]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Run.Insts.CoreCmpPartialEqRun.eq
  (self : signer.party.Run) (other : signer.party.Run) : Result Bool := do
  let (i, r) := self
  let (i1, r1) := other
  if i = i1
  then participant.Run.Insts.CoreCmpPartialEqRun.eq r r1
  else ok false

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::cmp::PartialEq<moulin_majority_full::signer::party::Run> for moulin_majority_full::signer::party::Run}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
impl_def signer.party.Run.Insts.CoreCmpPartialEqRun : core.cmp.PartialEq
  signer.party.Run signer.party.Run := {
  eq := signer.party.Run.Insts.CoreCmpPartialEqRun.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signer.party.Run.Insts.CoreCmpPartialEqRun
}

/-- [moulin_majority_full::signer::party::{impl core::cmp::Eq for moulin_majority_full::signer::party::Run}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Run.Insts.CoreCmpEq.assert_fields_are_eq
  (self : signer.party.Run) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::cmp::Eq for moulin_majority_full::signer::party::Run}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Run.Insts.CoreCmpEq : core.cmp.Eq signer.party.Run := {
  partialEqInst := signer.party.Run.Insts.CoreCmpPartialEqRun
  assert_fields_are_eq := signer.party.Run.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::signer::party::{impl core::clone::Clone for moulin_majority_full::signer::party::Batch}::clone]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Batch.Insts.CoreCloneClone.clone
  (self : signer.party.Batch) : Result signer.party.Batch := do
  ok self

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::clone::Clone for moulin_majority_full::signer::party::Batch}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Batch.Insts.CoreCloneClone : core.clone.Clone
  signer.party.Batch := {
  clone := signer.party.Batch.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::marker::Copy for moulin_majority_full::signer::party::Batch}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Batch.Insts.CoreMarkerCopy : core.marker.Copy
  signer.party.Batch := {
  cloneInst := signer.party.Batch.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::marker::StructuralPartialEq for moulin_majority_full::signer::party::Batch}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Batch.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq signer.party.Batch := {
}

/-- [moulin_majority_full::signer::party::{impl core::cmp::PartialEq<moulin_majority_full::signer::party::Batch> for moulin_majority_full::signer::party::Batch}::eq]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Batch.Insts.CoreCmpPartialEqBatch.eq
  (self : signer.party.Batch) (other : signer.party.Batch) : Result Bool := do
  signer.party.Run.Insts.CoreCmpPartialEqRun.eq self other

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::cmp::PartialEq<moulin_majority_full::signer::party::Batch> for moulin_majority_full::signer::party::Batch}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
impl_def signer.party.Batch.Insts.CoreCmpPartialEqBatch : core.cmp.PartialEq
  signer.party.Batch signer.party.Batch := {
  eq := signer.party.Batch.Insts.CoreCmpPartialEqBatch.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signer.party.Batch.Insts.CoreCmpPartialEqBatch
}

/-- [moulin_majority_full::signer::party::{impl core::cmp::Eq for moulin_majority_full::signer::party::Batch}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Batch.Insts.CoreCmpEq.assert_fields_are_eq
  (self : signer.party.Batch) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::cmp::Eq for moulin_majority_full::signer::party::Batch}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Batch.Insts.CoreCmpEq : core.cmp.Eq signer.party.Batch := {
  partialEqInst := signer.party.Batch.Insts.CoreCmpPartialEqBatch
  assert_fields_are_eq :=
    signer.party.Batch.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Batch}::run]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Batch.run
  (self : signer.party.Batch) : Result signer.party.Run := do
  ok self

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::marker::StructuralPartialEq for moulin_majority_full::signer::party::Next}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Next.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq signer.party.Next := {
}

/-- [moulin_majority_full::signer::party::{impl core::cmp::PartialEq<moulin_majority_full::signer::party::Next> for moulin_majority_full::signer::party::Next}::eq]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Next.Insts.CoreCmpPartialEqNext.eq
  (self : signer.party.Next) (other : signer.party.Next) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | signer.party.Next.Send __self_0 =>
      match other with
      | signer.party.Next.Send __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | signer.party.Next.Report _ => ok true
      | signer.party.Next.Ready _ => ok true
      | signer.party.Next.Last _ => ok true
      | signer.party.Next.Missed => ok true
      | signer.party.Next.Complaint _ => ok true
      | signer.party.Next.Reshared _ => ok true
    | signer.party.Next.Report __self_0 =>
      match other with
      | signer.party.Next.Send _ => ok true
      | signer.party.Next.Report __arg1_0 =>
        signer.values.Report.Insts.CoreCmpPartialEqReport.eq __self_0 __arg1_0
      | signer.party.Next.Ready _ => ok true
      | signer.party.Next.Last _ => ok true
      | signer.party.Next.Missed => ok true
      | signer.party.Next.Complaint _ => ok true
      | signer.party.Next.Reshared _ => ok true
    | signer.party.Next.Ready __self_0 =>
      match other with
      | signer.party.Next.Send _ => ok true
      | signer.party.Next.Report _ => ok true
      | signer.party.Next.Ready __arg1_0 =>
        signer.party.Batch.Insts.CoreCmpPartialEqBatch.eq __self_0 __arg1_0
      | signer.party.Next.Last _ => ok true
      | signer.party.Next.Missed => ok true
      | signer.party.Next.Complaint _ => ok true
      | signer.party.Next.Reshared _ => ok true
    | signer.party.Next.Last __self_0 =>
      match other with
      | signer.party.Next.Send _ => ok true
      | signer.party.Next.Report _ => ok true
      | signer.party.Next.Ready _ => ok true
      | signer.party.Next.Last __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | signer.party.Next.Missed => ok true
      | signer.party.Next.Complaint _ => ok true
      | signer.party.Next.Reshared _ => ok true
    | signer.party.Next.Missed => ok true
    | signer.party.Next.Complaint __self_0 =>
      match other with
      | signer.party.Next.Send _ => ok true
      | signer.party.Next.Report _ => ok true
      | signer.party.Next.Ready _ => ok true
      | signer.party.Next.Last _ => ok true
      | signer.party.Next.Missed => ok true
      | signer.party.Next.Complaint __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | signer.party.Next.Reshared _ => ok true
    | signer.party.Next.Reshared __self_0 =>
      match other with
      | signer.party.Next.Send _ => ok true
      | signer.party.Next.Report _ => ok true
      | signer.party.Next.Ready _ => ok true
      | signer.party.Next.Last _ => ok true
      | signer.party.Next.Missed => ok true
      | signer.party.Next.Complaint _ => ok true
      | signer.party.Next.Reshared __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
  else ok false

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::cmp::PartialEq<moulin_majority_full::signer::party::Next> for moulin_majority_full::signer::party::Next}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
impl_def signer.party.Next.Insts.CoreCmpPartialEqNext : core.cmp.PartialEq
  signer.party.Next signer.party.Next := {
  eq := signer.party.Next.Insts.CoreCmpPartialEqNext.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signer.party.Next.Insts.CoreCmpPartialEqNext
}

/-- [moulin_majority_full::signer::party::{impl core::cmp::Eq for moulin_majority_full::signer::party::Next}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Next.Insts.CoreCmpEq.assert_fields_are_eq
  (self : signer.party.Next) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::signer::party::{impl core::cmp::Eq for moulin_majority_full::signer::party::Next}]
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.party.Next.Insts.CoreCmpEq : core.cmp.Eq signer.party.Next := {
  partialEqInst := signer.party.Next.Insts.CoreCmpPartialEqNext
  assert_fields_are_eq :=
    signer.party.Next.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::signer::party::approval]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.approval
  (key_share1 : Array Std.U8 64#usize) (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice key_share1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, message ]))
  hash.hash (Rust.toStr "approval") s1

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::on]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.on
  (participant1 : participant.Participant) (number : Std.U64)
  (committee : signer.values.Committee) :
  Result signer.party.Signer
  := do
  let a ← signer.values.Committee.hash committee
  let t ← signer.values.Committee.title committee
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Array Std.U8 64#usize)
      ((Array Std.U8 64#usize) × (Option signer.values.Holding))
  ok
    {
      participant := participant1,
      number,
      committee := a,
      title := t,
      key_generations := 0#u64,
      messages := bm
    }

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::counting_from]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.counting_from
  (self : signer.party.Signer) (calls : Std.U64) :
  Result signer.party.Signer
  := do
  let p ← participant.Participant.count_from self.participant calls
  ok { self with participant := p }

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::approve_key_generation]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.approve_key_generation
  (self : signer.party.Signer) (committee : Array Std.U8 64#usize)
  (title : signer.values.Title) :
  Result ((core.result.Result Unit error.Error) × signer.party.Signer)
  := do
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.ne (core.cmp.PartialEqShared
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8))
      (core.cmp.PartialEqShared
      signer.values.Title.Insts.CoreCmpPartialEqTitle) (self.committee,
      self.title) (committee, title)
  if b
  then ok (core.result.Result.Err error.Error.NotMeant, self)
  else
    let (b1, p) ←
      participant.Participant.approve_key_generation self.participant
    if b1
    then
      let i ← self.key_generations + 1#u64
      ok (core.result.Result.Ok (),
        { self with participant := p, key_generations := i })
    else
      ok (core.result.Result.Err error.Error.KeyShareNameTaken,
        { self with participant := p })

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::key_generations_left]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.key_generations_left
  (self : signer.party.Signer) : Result Std.U64 := do
  ok self.key_generations

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::own_key_share]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.own_key_share
  (self : signer.party.Signer) (given : Slice Std.U8) :
  Result (Option (key_share.KeyShare × (alloc.vec.Vec Std.U8)))
  := do
  let o ← key_share.Report.read given
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ←
      participant.Participant.key_share self.participant val.committee val.name
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let reported ← key_share.KeyShare.reported val1
      ok (some (val1, reported))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (key_share.KeyShare × (alloc.vec.Vec Std.U8)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (key_share.KeyShare × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::own_report]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.own_report
  (self : signer.party.Signer) (given : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← signer.party.Signer.own_key_share self given
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, reported) := val
    ok (some reported)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::holds]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.holds
  (self : signer.party.Signer) (key1 : signer.values.Reported) :
  Result (core.result.Result Unit error.Error)
  := do
  let s := alloc.vec.Vec.deref key1.report
  let o ← signer.party.Signer.own_report self s
  match o with
  | none => ok (core.result.Result.Err error.Error.KeyNotHeld)
  | some reported =>
    let s1 := alloc.vec.Vec.deref reported
    let s2 := alloc.vec.Vec.deref key1.report
    let b ← link.same s1 s2
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err error.Error.KeyNotHeld)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::enter]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.enter
  (self : signer.party.Signer) («name» : Array Std.U8 64#usize)
  (message : Slice Std.U8) (holding : Option signer.values.Holding) :
  Result signer.party.Signer
  := do
  let p ← participant.Participant.approve self.participant «name» message
  let holding1 ← match holding with
                 | none => ok none
                 | some _ => ok holding
  let a ← signer.party.approval «name» message
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) self.messages a («name»,
      holding1)
  ok { self with participant := p, messages := bm }

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::approve]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.approve
  (self : signer.party.Signer) (key1 : signer.values.GroupKey)
  (kept : signer.values.Kept) (message : signer.values.Message) :
  Result ((core.result.Result Unit error.Error) × signer.party.Signer)
  := do
  let s ← signer.values.Message.as_bytes message
  let o ← core.slice.Slice.first s
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some key_share.HOLDS)
  if b
  then ok (core.result.Result.Err error.Error.KeyNotHeld, self)
  else
    let r ← signer.values.GroupKey.again key1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
      let r2 ← signer.party.Signer.holds self r1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ←
          signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
        let r4 ← signer.values.Reported.is r3 kept
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r5 ←
            signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
          let a ← signer.values.Reported.impl.name r5
          let s1 ← signer.values.Message.as_bytes message
          let self1 ← signer.party.Signer.enter self a s1 none
          ok (core.result.Result.Ok (), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame error.Error) residual
          ok (r5, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Error) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Error) residual
      ok (r1, self)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::own_kept]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.own_kept
  (self : signer.party.Signer) (given : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) ×
    signer.values.Kept))
  := do
  let o ← signer.party.Signer.own_key_share self given
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (own, reported) := val
    let a ← key_share.Committee.hash own.committee
    let a1 ← fips.PublicKey.tr own.key
    let a2 ← key_share.Committee.title own.committee
    let t ← signer.values.Title.from_bytes a2
    let kept ← signer.values.Kept.new a a1 t
    ok (some (reported, own.name, kept))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) × signer.values.Kept)
      residual

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::vouch]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.vouch
  (self : signer.party.Signer) (report : signer.values.Report)
  (kept : signer.values.Kept) :
  Result ((core.result.Result signer.values.Holding error.Error) ×
    signer.party.Signer)
  := do
  let s := alloc.vec.Vec.deref report
  let o ← signer.party.Signer.own_kept self s
  match o with
  | none => ok (core.result.Result.Err error.Error.KeyNotHeld, self)
  | some t =>
    let (reported, «name», own) := t
    let s1 := alloc.vec.Vec.deref reported
    let s2 := alloc.vec.Vec.deref report
    let b ← link.same s1 s2
    if b
    then
      let s3 ← lift (Array.to_slice kept)
      let s4 ← core.slice.SliceArray.as_flattened s3
      let s5 ← lift (Array.to_slice own)
      let s6 ← core.slice.SliceArray.as_flattened s5
      let b1 ← link.same s4 s6
      if b1
      then
        let s7 := alloc.vec.Vec.deref report
        let b2 ← participant.Participant.marked self.participant s7
        if b2
        then
          let s8 := alloc.vec.Vec.deref report
          let message ← key_share.holding s8
          let s9 := alloc.vec.Vec.deref message
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 message
          let self1 ← signer.party.Signer.enter self «name» s9 (some v)
          ok (core.result.Result.Ok message, self1)
        else ok (core.result.Result.Err error.Error.NoMark, self)
      else ok (core.result.Result.Err error.Error.NotMeant, self)
    else ok (core.result.Result.Err error.Error.KeyNotHeld, self)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::take_back]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.take_back
  (self : signer.party.Signer) («name» : Array Std.U8 64#usize)
  (message : Slice Std.U8) :
  Result (Bool × signer.party.Signer)
  := do
  let p ← participant.Participant.withdraw self.participant «name» message
  let a ← signer.party.approval «name» message
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Array Std.U8 64#usize))
      (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd
      64#usize core.cmp.OrdU8) self.messages a
  let b := core.option.Option.is_some o
  ok (b, { self with participant := p, messages := bm })

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::take_back_names]: loop body 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.party.Signer.take_back_names_loop.body
  (names : Slice (Array Std.U8 64#usize)) (message : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : signer.party.Signer)
  (taken : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × signer.party.Signer ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec (Array Std.U8
    64#usize)) × signer.party.Signer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, self))
  | some i =>
    let a ← Slice.index_usize names i
    let (b, self1) ← signer.party.Signer.take_back self a message
    if b
    then
      let a1 ← Slice.index_usize names i
      let taken1 ← alloc.vec.Vec.push taken a1
      ok (cont (iter1, self1, taken1))
    else ok (cont (iter1, self1, taken))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::take_back_names]: loop 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.party.Signer.take_back_names_loop
  (iter : core.ops.range.Range Std.Usize) (self : signer.party.Signer)
  (names : Slice (Array Std.U8 64#usize)) (message : Slice Std.U8)
  (taken : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × signer.party.Signer)
  := do
  loop
    (fun (iter1, self1, taken1) =>
      signer.party.Signer.take_back_names_loop.body names message iter1 self1
      taken1)
    (iter, self, taken)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::take_back_names]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.take_back_names
  (self : signer.party.Signer) (names : Slice (Array Std.U8 64#usize))
  (message : Slice Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × signer.party.Signer)
  := do
  let i := Slice.len names
  signer.party.Signer.take_back_names_loop { start := 0#usize, «end» := i }
    self names message (alloc.vec.Vec.new (Array Std.U8 64#usize))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_bytes]: loop body 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_bytes_loop0.body
  (held : alloc.collections.btree.map.Iter (Array Std.U8 64#usize) ((Array
  Std.U8 64#usize) × (Option signer.values.Holding)))
  (names : alloc.collections.btree.map.BTreeMap (Array Std.U8 64#usize) Unit
  Global) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Array Std.U8
    64#usize) ((Array Std.U8 64#usize) × (Option signer.values.Holding))) ×
    (alloc.collections.btree.map.BTreeMap (Array Std.U8 64#usize) Unit Global))
    (alloc.collections.btree.map.BTreeMap (Array Std.U8 64#usize) Unit Global))
  := do
  let (o, held1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      held
  match o with
  | none => ok (done names)
  | some p =>
    let (_, («name», _)) := p
    let (_, names1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) names «name» ()
    ok (cont (held1, names1))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_bytes]: loop 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_bytes_loop0
  (held : alloc.collections.btree.map.Iter (Array Std.U8 64#usize) ((Array
  Std.U8 64#usize) × (Option signer.values.Holding)))
  (names : alloc.collections.btree.map.BTreeMap (Array Std.U8 64#usize) Unit
  Global) :
  Result (alloc.collections.btree.map.BTreeMap (Array Std.U8 64#usize) Unit
    Global)
  := do
  loop
    (fun (held1, names1) => signer.party.Signer.withdraw_bytes_loop0.body held1
      names1)
    (held, names)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_bytes]: loop body 1:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_bytes_loop1.body
  (names : alloc.collections.btree.map.Iter (Array Std.U8 64#usize) Unit)
  (listed : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Array Std.U8
    64#usize) Unit) × (alloc.vec.Vec (Array Std.U8 64#usize))) (alloc.vec.Vec
    (Array Std.U8 64#usize)))
  := do
  let (o, names1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      names
  match o with
  | none => ok (done listed)
  | some p =>
    let («name», _) := p
    let listed1 ← alloc.vec.Vec.push listed «name»
    ok (cont (names1, listed1))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_bytes]: loop 1:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_bytes_loop1
  (names : alloc.collections.btree.map.Iter (Array Std.U8 64#usize) Unit)
  (listed : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (names1, listed1) => signer.party.Signer.withdraw_bytes_loop1.body
      names1 listed1)
    (names, listed)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_bytes]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.withdraw_bytes
  (self : signer.party.Signer) (message : Slice Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × signer.party.Signer)
  := do
  let names ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Array Std.U8 64#usize)
      Unit
  let held ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.messages
  let names1 ← signer.party.Signer.withdraw_bytes_loop0 held names
  let names2 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      names1
  let listed ←
    signer.party.Signer.withdraw_bytes_loop1 names2 (alloc.vec.Vec.new (Array
      Std.U8 64#usize))
  let s := alloc.vec.Vec.deref listed
  signer.party.Signer.take_back_names self s message

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::take_back_each]: loop body 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.party.Signer.take_back_each_loop.body
  (listed : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : signer.party.Signer)
  (taken : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × signer.party.Signer ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec (Array Std.U8
    64#usize)) × signer.party.Signer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, self))
  | some i =>
    let (a, _) ← Slice.index_usize listed i
    let (_, v) ← Slice.index_usize listed i
    let s := alloc.vec.Vec.deref v
    let (b, self1) ← signer.party.Signer.take_back self a s
    if b
    then
      let (a1, _) ← Slice.index_usize listed i
      let taken1 ← alloc.vec.Vec.push taken a1
      ok (cont (iter1, self1, taken1))
    else ok (cont (iter1, self1, taken))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::take_back_each]: loop 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.party.Signer.take_back_each_loop
  (iter : core.ops.range.Range Std.Usize) (self : signer.party.Signer)
  (listed : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  (taken : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × signer.party.Signer)
  := do
  loop
    (fun (iter1, self1, taken1) => signer.party.Signer.take_back_each_loop.body
      listed iter1 self1 taken1)
    (iter, self, taken)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::take_back_each]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.take_back_each
  (self : signer.party.Signer)
  (listed : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × signer.party.Signer)
  := do
  let i := Slice.len listed
  signer.party.Signer.take_back_each_loop { start := 0#usize, «end» := i } self
    listed (alloc.vec.Vec.new (Array Std.U8 64#usize))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_vouches]: loop body 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_vouches_loop0.body
  (held : alloc.collections.btree.map.Iter (Array Std.U8 64#usize) ((Array
  Std.U8 64#usize) × (Option signer.values.Holding)))
  (vouched : alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
  (Array Std.U8 64#usize)) (alloc.vec.Vec Std.U8) Global) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Array Std.U8
    64#usize) ((Array Std.U8 64#usize) × (Option signer.values.Holding))) ×
    (alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) × (Array
    Std.U8 64#usize)) (alloc.vec.Vec Std.U8) Global))
    (alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) × (Array
    Std.U8 64#usize)) (alloc.vec.Vec Std.U8) Global))
  := do
  let (o, held1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      held
  match o with
  | none => ok (done vouched)
  | some p =>
    let (approval, («name», holding)) := p
    match holding with
    | none => ok (cont (held1, vouched))
    | some holding1 =>
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 holding1
      let (_, vouched1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize
          core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8))
          vouched («name», approval) v
      ok (cont (held1, vouched1))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_vouches]: loop 0:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_vouches_loop0
  (held : alloc.collections.btree.map.Iter (Array Std.U8 64#usize) ((Array
  Std.U8 64#usize) × (Option signer.values.Holding)))
  (vouched : alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
  (Array Std.U8 64#usize)) (alloc.vec.Vec Std.U8) Global) :
  Result (alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize)) (alloc.vec.Vec Std.U8) Global)
  := do
  loop
    (fun (held1, vouched1) => signer.party.Signer.withdraw_vouches_loop0.body
      held1 vouched1)
    (held, vouched)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_vouches]: loop body 1:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_vouches_loop1.body
  (vouched : alloc.collections.btree.map.Iter ((Array Std.U8 64#usize) × (Array
  Std.U8 64#usize)) (alloc.vec.Vec Std.U8))
  (listed : alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter ((Array Std.U8
    64#usize) × (Array Std.U8 64#usize)) (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))))
    (alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))))
  := do
  let (o, vouched1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      vouched
  match o with
  | none => ok (done listed)
  | some p =>
    let ((«name», _), holding) := p
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 holding
    let listed1 ← alloc.vec.Vec.push listed («name», v)
    ok (cont (vouched1, listed1))

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_vouches]: loop 1:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.party.Signer.withdraw_vouches_loop1
  (vouched : alloc.collections.btree.map.Iter ((Array Std.U8 64#usize) × (Array
  Std.U8 64#usize)) (alloc.vec.Vec Std.U8))
  (listed : alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (vouched1, listed1) => signer.party.Signer.withdraw_vouches_loop1.body
      vouched1 listed1)
    (vouched, listed)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::withdraw_vouches]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.withdraw_vouches
  (self : signer.party.Signer) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × signer.party.Signer)
  := do
  let vouched ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new ((Array Std.U8 64#usize) ×
      (Array Std.U8 64#usize)) (alloc.vec.Vec Std.U8)
  let held ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.messages
  let vouched1 ← signer.party.Signer.withdraw_vouches_loop0 held vouched
  let vouched2 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      vouched1
  let listed ←
    signer.party.Signer.withdraw_vouches_loop1 vouched2 (alloc.vec.Vec.new
      ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  let s := alloc.vec.Vec.deref listed
  signer.party.Signer.take_back_each self s

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::approve_resharing]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.approve_resharing
  (self : signer.party.Signer) (key1 : signer.values.GroupKey)
  (old : Array Std.U8 64#usize) (new : signer.values.Committee)
  (word : Array Std.U8 64#usize) (runs : Std.U64) :
  Result ((core.result.Result Unit error.Error) × signer.party.Signer)
  := do
  let r ← signer.values.GroupKey.again key1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
    let r2 ← signer.party.Signer.holds self r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r3 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
      let a ← signer.values.Committee.hash r3.committee
      let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a old
      if b
      then ok (core.result.Result.Err error.Error.NotMeant, self)
      else
        let r4 ← signer.values.GroupKey.may_move val new word
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          if runs = 0#u64
          then ok (core.result.Result.Err error.Error.BadResharing, self)
          else
            let r5 ←
              signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
            let a1 ← signer.values.Reported.impl.name r5
            let s ← signer.values.Committee.as_bytes new
            let (b1, p) ←
              participant.Participant.approve_resharing self.participant a1 s
                runs
            if b1
            then ok (core.result.Result.Ok (), { self with participant := p })
            else
              ok (core.result.Result.Err error.Error.BadCommittee,
                { self with participant := p })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame error.Error) residual
          ok (r5, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Error) residual
      ok (r3, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::approve_joining]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.approve_joining
  (self : signer.party.Signer) (key1 : signer.values.GroupKey)
  (old : Array Std.U8 64#usize) (new : signer.values.Committee)
  (word : Array Std.U8 64#usize) (runs : Std.U64) :
  Result ((core.result.Result Unit error.Error) × signer.party.Signer)
  := do
  let r ← signer.values.GroupKey.again key1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
    let a ← signer.values.Committee.hash r1.committee
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a old
    if b
    then ok (core.result.Result.Err error.Error.NotMeant, self)
    else
      let r2 ← signer.values.GroupKey.may_move val new word
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if runs = 0#u64
        then ok (core.result.Result.Err error.Error.BadResharing, self)
        else
          let r3 ←
            signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
          let s := alloc.vec.Vec.deref r3.report
          let r4 ←
            signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref val
          let s1 ← signer.values.Committee.as_bytes r4.committee
          let s2 ← signer.values.Committee.as_bytes new
          let (b1, p) ←
            participant.Participant.approve_joining self.participant s s1 s2
              runs
          if b1
          then ok (core.result.Result.Ok (), { self with participant := p })
          else
            let a1 ← signer.values.Committee.hash new
            let b2 ← participant.Participant.lacks p a1
            if b2
            then
              ok (core.result.Result.Err error.Error.OtherKeyFile,
                { self with participant := p })
            else
              ok (core.result.Result.Err error.Error.KeyShareNameTaken,
                { self with participant := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Error) residual
        ok (r3, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::resharings_left]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.resharings_left
  (self : signer.party.Signer) (key1 : signer.values.GroupKey)
  (new : signer.values.Committee) :
  Result (Array Std.U64 2#usize)
  := do
  let r ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref key1
  let a ← signer.values.Reported.impl.name r
  let a1 ← signer.values.Committee.hash new
  participant.Participant.resharings_left self.participant a a1

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::unapproved]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.unapproved
  (self : signer.party.Signer) (task1 : task.Task) (new : Bool) :
  Result Bool
  := do
  match task1.key_share with
  | none => ok false
  | some key_share1 =>
    match task1.new with
    | none => ok false
    | some committee =>
      let a ←
        participant.Participant.resharings_left self.participant key_share1
          committee
      let i ← lift (UScalar.cast_fromBool .Usize new)
      let i1 ← Array.index_usize a i
      ok (i1 = 0#u64)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::started]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.started
  (self : signer.party.Signer) (task1 : signer.values.Task) (new : Bool)
  (started : core.result.Result (participant.Run × (alloc.vec.Vec Std.U8)) End)
  :
  Result ((core.result.Result (signer.party.Run × (alloc.vec.Vec Std.U8))
    error.Error) × signer.party.Signer)
  := do
  let s := alloc.vec.Vec.deref task1
  let read ← task.Task.read s
  let refused : Bool ←
    match started with
    | core.result.Result.Ok _ => ok false
    | core.result.Result.Err «end» =>
      do
      let e ← error.Error.Insts.CoreConvertFromEnd.from «end»
      match e with
      | error.Error.TaskRefused _ => ok true
      | error.Error.OwnEntryChanged => ok false
      | error.Error.BadEncoding => ok false
      | error.Error.EchoFailed => ok false
      | error.Error.NotASquare => ok false
      | error.Error.BadKemInput => ok false
      | error.Error.TooFewCandidates => ok false
      | error.Error.KeyShareNameTaken => ok false
      | error.Error.KeyShareNotStored => ok false
      | error.Error.MarkNotStored => ok false
      | error.Error.SigningRefused => ok false
      | error.Error.CoinInconsistent => ok false
      | error.Error.CoinRefused => ok false
      | error.Error.RevealedValueFalse => ok false
      | error.Error.SharesModQInconsistent => ok false
      | error.Error.KeyRefused => ok false
      | error.Error.DealtMisfit => ok false
      | error.Error.OpenedMisfit => ok false
      | error.Error.RowsDiffer => ok false
      | error.Error.AuditFailed => ok false
      | error.Error.EndRefused => ok false
      | error.Error.StreamSpent => ok false
      | error.Error.Disclosed => ok false
      | error.Error.SourceFailed => ok false
      | error.Error.BadMessage => ok false
      | error.Error.NoSuchRun => ok false
      | error.Error.Unapproved => ok false
      | error.Error.BadCommittee => ok false
      | error.Error.ReportsDisagree => ok false
      | error.Error.BadKeyFile => ok false
      | error.Error.CertificateFalse => ok false
      | error.Error.NotMeant => ok false
      | error.Error.WordDiffers => ok false
      | error.Error.OtherKeyFile => ok false
      | error.Error.KeyNotHeld => ok false
      | error.Error.NoMark => ok false
      | error.Error.ContextTooLong => ok false
      | error.Error.BadBatch => ok false
      | error.Error.BadResharing => ok false
  let (read1, keygen) ←
    match read with
    | none => ok (none, false)
    | some task2 =>
      do
      let keygen1 ←
        task.Kind.Insts.CoreCmpPartialEqKind.eq task2.kind
          task.Kind.KeyGeneration
      ok (read, keygen1)
  if refused
  then
    match read1 with
    | none =>
      ok (core.result.Result.Err (error.Error.TaskRefused error.Refusal.Form),
        self)
    | some task2 =>
      if keygen
      then
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
            task2.committee self.committee
        if b
        then
          ok (core.result.Result.Err (error.Error.TaskRefused
            error.Refusal.OtherCommittee), self)
        else
          if self.key_generations = 0#u64
          then
            ok (core.result.Result.Err (error.Error.TaskRefused
              error.Refusal.NotApproved), self)
          else
            if new
            then
              let b1 ← signer.party.Signer.unapproved self task2 true
              if b1
              then
                ok (core.result.Result.Err (error.Error.TaskRefused
                  error.Refusal.NotApproved), self)
              else
                ok (core.result.Result.Err (error.Error.TaskRefused
                  error.Refusal.Other), self)
            else
              let b1 ← signer.party.Signer.unapproved self task2 false
              if b1
              then
                ok (core.result.Result.Err (error.Error.TaskRefused
                  error.Refusal.NotApproved), self)
              else
                ok (core.result.Result.Err (error.Error.TaskRefused
                  error.Refusal.Other), self)
      else
        if new
        then
          let b ← signer.party.Signer.unapproved self task2 true
          if b
          then
            ok (core.result.Result.Err (error.Error.TaskRefused
              error.Refusal.NotApproved), self)
          else
            ok (core.result.Result.Err (error.Error.TaskRefused
              error.Refusal.Other), self)
        else
          let b ←
            participant.Participant.lacks self.participant task2.committee
          if b
          then
            ok (core.result.Result.Err (error.Error.TaskRefused
              error.Refusal.NoKeyShare), self)
          else
            let b1 ← signer.party.Signer.unapproved self task2 false
            if b1
            then
              ok (core.result.Result.Err (error.Error.TaskRefused
                error.Refusal.NotApproved), self)
            else
              ok (core.result.Result.Err (error.Error.TaskRefused
                error.Refusal.Other), self)
  else
    let self1 ←
      if keygen
      then
        do
        let i ← lift (core.num.U64.saturating_sub self.key_generations 1#u64)
        ok { self with key_generations := i }
      else ok self
    match started with
    | core.result.Result.Ok p =>
      let (run, message) := p
      ok (core.result.Result.Ok ((self1.number, run), message), self1)
    | core.result.Result.Err «end» =>
      let e ←
        core.convert.IntoFrom.into error.Error.Insts.CoreConvertFromEnd «end»
      ok (core.result.Result.Err e, self1)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::start]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.start
  (self : signer.party.Signer) (task1 : signer.values.Task) :
  Result ((core.result.Result (signer.party.Run × (alloc.vec.Vec Std.U8))
    error.Error) × signer.party.Signer)
  := do
  let (r, p) ← participant.Participant.sound self.participant
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref task1
    let (started, p1) ← participant.Participant.start p s
    signer.party.Signer.started { self with participant := p1 } task1 false
      started
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (signer.party.Run × (alloc.vec.Vec Std.U8))
        error.Error.Insts.CoreConvertFromEnd residual
    ok (r1, { self with participant := p })

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::join]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.join
  (self : signer.party.Signer) (task1 : signer.values.Task) :
  Result ((core.result.Result (signer.party.Run × (alloc.vec.Vec Std.U8))
    error.Error) × signer.party.Signer)
  := do
  let (r, p) ← participant.Participant.sound self.participant
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref task1
    let (started, p1) ← participant.Participant.join p s
    signer.party.Signer.started { self with participant := p1 } task1 true
      started
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (signer.party.Run × (alloc.vec.Vec Std.U8))
        error.Error.Insts.CoreConvertFromEnd residual
    ok (r1, { self with participant := p })

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::own]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.own
  (self : signer.party.Signer) (run : signer.party.Run) :
  Result (core.result.Result participant.Run error.Error)
  := do
  let (i, r) := run
  if i = self.number
  then ok (core.result.Result.Ok r)
  else ok (core.result.Result.Err error.Error.NoSuchRun)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::asked]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.asked
  (self : signer.party.Signer) (batch1 : signer.party.Batch)
  (opening : signer.values.Opening) :
  Result (Option ((Array Std.U8 64#usize) × (Slice Std.U8)))
  := do
  let r ← signer.party.Signer.own self batch1
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref opening
    participant.Participant.asked self.participant val s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U8 64#usize) × (Slice Std.U8)) residual

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::attempts_left]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.attempts_left
  (self : signer.party.Signer) (batch1 : signer.party.Batch) :
  Result Std.Usize
  := do
  let r ← signer.party.Signer.own self batch1
  match r with
  | core.result.Result.Ok run =>
    participant.Participant.attempts_left self.participant run
  | core.result.Result.Err _ => ok 0#usize

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::open_signing]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.open_signing
  (self : signer.party.Signer) (batch1 : signer.party.Batch)
  (opening : signer.values.Opening) :
  Result ((core.result.Result (signer.party.Run × (alloc.vec.Vec Std.U8))
    error.Error) × signer.party.Signer)
  := do
  let (r, p) ← participant.Participant.sound self.participant
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ←
      signer.party.Signer.asked { self with participant := p } batch1 opening
    let r1 ← core.option.Option.ok_or o error.Error.NoSuchRun
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue p1 =>
      let (key_share1, message) := p1
      let a ← signer.party.approval key_share1 message
      let b ←
        alloc.collections.btree.map.BTreeMap.contains_key
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Array Std.U8
          64#usize)) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
          (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) self.messages a
      if b
      then
        let r2 ← signer.party.Signer.own { self with participant := p } batch1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s := alloc.vec.Vec.deref opening
          let (r3, p2) ← participant.Participant.signing p val s
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (run, s1) := val1
            match s1 with
            | participant.Step.Send message1 =>
              ok (core.result.Result.Ok ((self.number, run), message1),
                { self with participant := p2 })
            | participant.Step.Report _ => fail panic
            | participant.Step.Ready => fail panic
            | participant.Step.Last _ => fail panic
            | participant.Step.Rejected => fail panic
            | participant.Step.Complaint _ => fail panic
            | participant.Step.Listen => fail panic
            | participant.Step.Reshared _ => fail panic
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (signer.party.Run × (alloc.vec.Vec Std.U8))
                error.Error.Insts.CoreConvertFromEnd residual
            ok (r4, { self with participant := p2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (signer.party.Run × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame error.Error) residual
          ok (r3, { self with participant := p })
      else
        ok (core.result.Result.Err error.Error.Unapproved,
          { self with participant := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (signer.party.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Error) residual
      ok (r2, { self with participant := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (signer.party.Run × (alloc.vec.Vec Std.U8))
        error.Error.Insts.CoreConvertFromEnd residual
    ok (r1, { self with participant := p })

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::step]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.step
  (self : signer.party.Signer) (run : signer.party.Run) (reply : link.Reply) :
  Result ((core.result.Result signer.party.Next error.Error) ×
    signer.party.Signer)
  := do
  let r ← signer.party.Signer.own self run
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, p) ← participant.Participant.step self.participant val reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | participant.Step.Send message =>
        ok (core.result.Result.Ok (signer.party.Next.Send message),
          { self with participant := p })
      | participant.Step.Report report =>
        let s := alloc.vec.Vec.deref report
        let b ← participant.Participant.mark p s
        if b
        then
          ok (core.result.Result.Ok (signer.party.Next.Report report),
            { self with participant := p })
        else
          ok (core.result.Result.Err error.Error.MarkNotStored,
            { self with participant := p })
      | participant.Step.Ready =>
        ok (core.result.Result.Ok (signer.party.Next.Ready run),
          { self with participant := p })
      | participant.Step.Last message =>
        ok (core.result.Result.Ok (signer.party.Next.Last message),
          { self with participant := p })
      | participant.Step.Rejected =>
        ok (core.result.Result.Ok signer.party.Next.Missed,
          { self with participant := p })
      | participant.Step.Complaint message =>
        ok (core.result.Result.Ok (signer.party.Next.Complaint message),
          { self with participant := p })
      | participant.Step.Listen =>
        ok (core.result.Result.Ok (signer.party.Next.Send (alloc.vec.Vec.new
          Std.U8)), { self with participant := p })
      | participant.Step.Reshared message =>
        ok (core.result.Result.Ok (signer.party.Next.Reshared message),
          { self with participant := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.party.Next error.Error.Insts.CoreConvertFromEnd residual
      ok (r2, { self with participant := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.party.Next (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::disclose]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.disclose
  (self : signer.party.Signer) (run : signer.party.Run) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Error) ×
    signer.party.Signer)
  := do
  let r ← signer.party.Signer.own self run
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, p) ← participant.Participant.disclose self.participant val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok val1, { self with participant := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) error.Error.Insts.CoreConvertFromEnd residual
      ok (r2, { self with participant := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::party::{moulin_majority_full::signer::party::Signer}::end]:
    Source: 'moulin/majority-full/src/signer/party.rs' -/
def _root_.moulin_majority_full.signer.party.Signer.end
  (self : signer.party.Signer) (run : signer.party.Run) :
  Result signer.party.Signer
  := do
  let r ← signer.party.Signer.own self run
  match r with
  | core.result.Result.Ok run1 =>
    let p ← participant.Participant.end self.participant run1
    ok { self with participant := p }
  | core.result.Result.Err _ => ok self

end moulin_majority_full
