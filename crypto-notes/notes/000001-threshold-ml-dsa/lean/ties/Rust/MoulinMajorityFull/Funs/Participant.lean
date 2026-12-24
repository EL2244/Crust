-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Batch
import Rust.MoulinMajorityFull.Funs.CoreSrcArrayEquality
import Rust.MoulinMajorityFull.Funs.CoreSrcArrayMod
import Rust.MoulinMajorityFull.Funs.CoreSrcBorrow
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.PackedShape
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.ResharingApproval
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Signing
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Chain
import Rust.MoulinMajorityFull.Models.ChainNew
import Rust.MoulinMajorityFull.Models.Guard
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Host
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Batch
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkLine
import Rust.MoulinMajorityFull.Types.Participant
import Rust.MoulinMajorityFull.Types.ParticipantRuns
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::participant::{impl moulin_majority_full::participant::Filled for ()}::filled]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.Tuple.Insts.Moulin_majority_fullParticipantFilled.filled
  (_ : Unit) : Result Bool := do
  ok true

/-- Trait implementation: [moulin_majority_full::participant::{impl moulin_majority_full::participant::Filled for ()}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.Tuple.Insts.Moulin_majority_fullParticipantFilled : participant.Filled Unit
  := {
  filled := Tuple.Insts.Moulin_majority_fullParticipantFilled.filled
}

/-- [moulin_majority_full::participant::{impl moulin_majority_full::participant::Filled for core::result::Result<(), E>}::filled]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.core.result.ResultTupleE.Insts.Moulin_majority_fullParticipantFilled.filled
  {E : Type} (self : core.result.Result Unit E) : Result Bool := do
  core.result.Result.is_ok self

/-- Trait implementation: [moulin_majority_full::participant::{impl moulin_majority_full::participant::Filled for core::result::Result<(), E>}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.core.result.ResultTupleE.Insts.Moulin_majority_fullParticipantFilled (E :
  Type) : participant.Filled (core.result.Result Unit E) := {
  filled :=
    core.result.ResultTupleE.Insts.Moulin_majority_fullParticipantFilled.filled
}

/-- [moulin_majority_full::participant::{impl core::clone::Clone for moulin_majority_full::participant::Run}::clone]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Run.Insts.CoreCloneClone.clone
  (self : participant.Run) : Result participant.Run := do
  ok self

/-- Trait implementation: [moulin_majority_full::participant::{impl core::clone::Clone for moulin_majority_full::participant::Run}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.participant.Run.Insts.CoreCloneClone : core.clone.Clone participant.Run
  := {
  clone := participant.Run.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::participant::{impl core::marker::Copy for moulin_majority_full::participant::Run}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.participant.Run.Insts.CoreMarkerCopy : core.marker.Copy participant.Run
  := {
  cloneInst := participant.Run.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::participant::{impl core::marker::StructuralPartialEq for moulin_majority_full::participant::Run}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.participant.Run.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq participant.Run := {
}

/-- [moulin_majority_full::participant::{impl core::cmp::PartialEq<moulin_majority_full::participant::Run> for moulin_majority_full::participant::Run}::eq]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Run.Insts.CoreCmpPartialEqRun.eq
  (self : participant.Run) (other : participant.Run) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [moulin_majority_full::participant::{impl core::cmp::PartialEq<moulin_majority_full::participant::Run> for moulin_majority_full::participant::Run}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
impl_def participant.Run.Insts.CoreCmpPartialEqRun : core.cmp.PartialEq
  participant.Run participant.Run := {
  eq := participant.Run.Insts.CoreCmpPartialEqRun.eq
  ne := core.cmp.PartialEq.ne.trait_default
    participant.Run.Insts.CoreCmpPartialEqRun
}

/-- [moulin_majority_full::participant::{impl core::cmp::Eq for moulin_majority_full::participant::Run}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Run.Insts.CoreCmpEq.assert_fields_are_eq
  (self : participant.Run) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::participant::{impl core::cmp::Eq for moulin_majority_full::participant::Run}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.participant.Run.Insts.CoreCmpEq : core.cmp.Eq participant.Run := {
  partialEqInst := participant.Run.Insts.CoreCmpPartialEqRun
  assert_fields_are_eq := participant.Run.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::participant::{impl core::cmp::Ord for moulin_majority_full::participant::Run}::cmp]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Run.Insts.CoreCmpOrd.cmp
  (self : participant.Run) (other : participant.Run) : Result Ordering := do
  ok (core.cmp.impls.OrdU64.cmp self other)

/-- [moulin_majority_full::participant::{impl core::cmp::PartialOrd<moulin_majority_full::participant::Run> for moulin_majority_full::participant::Run}::partial_cmp]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Run.Insts.CoreCmpPartialOrdRun.partial_cmp
  (self : participant.Run) (other : participant.Run) :
  Result (Option Ordering)
  := do
  let o ← participant.Run.Insts.CoreCmpOrd.cmp self other
  ok (some o)

/-- Trait implementation: [moulin_majority_full::participant::{impl core::cmp::PartialOrd<moulin_majority_full::participant::Run> for moulin_majority_full::participant::Run}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
impl_def participant.Run.Insts.CoreCmpPartialOrdRun : core.cmp.PartialOrd
  participant.Run participant.Run := {
  partialEqInst := participant.Run.Insts.CoreCmpPartialEqRun
  partial_cmp := participant.Run.Insts.CoreCmpPartialOrdRun.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default
    participant.Run.Insts.CoreCmpPartialOrdRun
}

/-- Trait implementation: [moulin_majority_full::participant::{impl core::cmp::Ord for moulin_majority_full::participant::Run}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
impl_def participant.Run.Insts.CoreCmpOrd : core.cmp.Ord participant.Run := {
  eqInst := participant.Run.Insts.CoreCmpEq
  partialOrdInst := participant.Run.Insts.CoreCmpPartialOrdRun
  cmp := participant.Run.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default participant.Run.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default participant.Run.Insts.CoreCmpOrd
}

/-- Trait implementation: [moulin_majority_full::participant::{impl core::marker::StructuralPartialEq for moulin_majority_full::participant::Step}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.participant.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq participant.Step := {
}

/-- [moulin_majority_full::participant::{impl core::cmp::PartialEq<moulin_majority_full::participant::Step> for moulin_majority_full::participant::Step}::eq]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Step.Insts.CoreCmpPartialEqStep.eq
  (self : participant.Step) (other : participant.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | participant.Step.Send __self_0 =>
      match other with
      | participant.Step.Send __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | participant.Step.Report _ => ok true
      | participant.Step.Ready => ok true
      | participant.Step.Last _ => ok true
      | participant.Step.Rejected => ok true
      | participant.Step.Complaint _ => ok true
      | participant.Step.Listen => ok true
      | participant.Step.Reshared _ => ok true
    | participant.Step.Report __self_0 =>
      match other with
      | participant.Step.Send _ => ok true
      | participant.Step.Report __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | participant.Step.Ready => ok true
      | participant.Step.Last _ => ok true
      | participant.Step.Rejected => ok true
      | participant.Step.Complaint _ => ok true
      | participant.Step.Listen => ok true
      | participant.Step.Reshared _ => ok true
    | participant.Step.Ready => ok true
    | participant.Step.Last __self_0 =>
      match other with
      | participant.Step.Send _ => ok true
      | participant.Step.Report _ => ok true
      | participant.Step.Ready => ok true
      | participant.Step.Last __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | participant.Step.Rejected => ok true
      | participant.Step.Complaint _ => ok true
      | participant.Step.Listen => ok true
      | participant.Step.Reshared _ => ok true
    | participant.Step.Rejected => ok true
    | participant.Step.Complaint __self_0 =>
      match other with
      | participant.Step.Send _ => ok true
      | participant.Step.Report _ => ok true
      | participant.Step.Ready => ok true
      | participant.Step.Last _ => ok true
      | participant.Step.Rejected => ok true
      | participant.Step.Complaint __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | participant.Step.Listen => ok true
      | participant.Step.Reshared _ => ok true
    | participant.Step.Listen => ok true
    | participant.Step.Reshared __self_0 =>
      match other with
      | participant.Step.Send _ => ok true
      | participant.Step.Report _ => ok true
      | participant.Step.Ready => ok true
      | participant.Step.Last _ => ok true
      | participant.Step.Rejected => ok true
      | participant.Step.Complaint _ => ok true
      | participant.Step.Listen => ok true
      | participant.Step.Reshared __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
  else ok false

/-- Trait implementation: [moulin_majority_full::participant::{impl core::cmp::PartialEq<moulin_majority_full::participant::Step> for moulin_majority_full::participant::Step}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
impl_def participant.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq
  participant.Step participant.Step := {
  eq := participant.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    participant.Step.Insts.CoreCmpPartialEqStep
}

/-- [moulin_majority_full::participant::{impl core::cmp::Eq for moulin_majority_full::participant::Step}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : participant.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::participant::{impl core::cmp::Eq for moulin_majority_full::participant::Step}]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.participant.Step.Insts.CoreCmpEq : core.cmp.Eq participant.Step := {
  partialEqInst := participant.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := participant.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::participant::place_of]: loop body 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.participant.place_of_loop.body
  (parties : Slice Std.U8) (party : Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some place =>
    let i ← Slice.index_usize parties place
    if i = party
    then ok (done o)
    else ok (cont iter1)

/-- [moulin_majority_full::participant::place_of]: loop 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.participant.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (party : Std.U8) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => participant.place_of_loop.body parties party iter1)
    iter

/-- [moulin_majority_full::participant::place_of]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.place_of
  (parties : Slice Std.U8) (party : Std.U8) : Result (Option Std.Usize) := do
  let i := Slice.len parties
  participant.place_of_loop { start := 0#usize, «end» := i } parties party

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::on]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.on
  (host : participant.host.Host) (committee : Slice Std.U8) :
  Result (Option participant.Participant)
  := do
  let o ← key_share.Committee.read committee
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let messages ←
      alloc.collections.btree.map.BTreeMapKVGlobal.new (Array Std.U8 64#usize)
        Unit
    let signings ←
      alloc.collections.btree.map.BTreeMapKVGlobal.new participant.Run (Array
        Std.U8 64#usize)
    let waiting ←
      alloc.collections.btree.map.BTreeMapKVGlobal.new participant.Run
        (participant.Run × Std.Usize × (participant.host.Chain
        participant.runs.Done))
    let ready ←
      alloc.collections.btree.map.BTreeMapKVGlobal.new participant.Run
        batch.Ready
    let resharings ←
      resharing.approval.Approvals.Insts.CoreDefaultDefault.default
    ok (some
      {
        host,
        committee := val,
        key_generations := 0#u64,
        messages,
        signings,
        resharings,
        waiting,
        ready,
        started := 0#u64
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      participant.Participant residual

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::count_from]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.count_from
  (self : participant.Participant) (calls : Std.U64) :
  Result participant.Participant
  := do
  let h ← participant.host.Host.count_from self.host calls
  ok { self with host := h }

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::lacks]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.lacks
  (self : participant.Participant) (committee : Array Std.U8 64#usize) :
  Result Bool
  := do
  participant.host.Host.lacks self.host committee

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::mark]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.mark
  (self : participant.Participant) (report : Slice Std.U8) : Result Bool := do
  participant.host.Host.mark self.host report

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::marked]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.marked
  (self : participant.Participant) (report : Slice Std.U8) : Result Bool := do
  participant.host.Host.marked self.host report

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::approve_key_generation]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.approve_key_generation
  (self : participant.Participant) :
  Result (Bool × participant.Participant)
  := do
  let a ← key_share.Committee.hash self.committee
  let b ← participant.host.Host.lacks self.host a
  if b
  then
    let i ← self.key_generations + 1#u64
    ok (true, { self with key_generations := i })
  else ok (false, self)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::approve]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.approve
  (self : participant.Participant) (key_share1 : Array Std.U8 64#usize)
  (message : Slice Std.U8) :
  Result participant.Participant
  := do
  let s ← lift (Array.to_slice key_share1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, message ]))
  let a ← hash.hash (Rust.toStr "approval") s1
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) self.messages a ()
  ok { self with messages := bm }

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::approve_resharing]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.approve_resharing
  (self : participant.Participant) (key_share1 : Array Std.U8 64#usize)
  (new : Slice Std.U8) (runs : Std.U64) :
  Result (Bool × participant.Participant)
  := do
  let (b, a) ←
    resharing.approval.Approvals.reshare self.resharings key_share1 new runs
  ok (b, { self with resharings := a })

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::approve_joining]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.approve_joining
  (self : participant.Participant) (report : Slice Std.U8) (old : Slice Std.U8)
  (new : Slice Std.U8) (runs : Std.U64) :
  Result (Bool × participant.Participant)
  := do
  let o ← key_share.Committee.read new
  let (self1, taken) ←
    match o with
    | none => ok (self, true)
    | some committee =>
      do
      let a ← key_share.Committee.hash committee
      let b ← participant.host.Host.lacks self.host a
      ok (self, ¬ b)
  if taken
  then ok (false, self1)
  else
    let (b, a) ←
      resharing.approval.Approvals.join self1.resharings report old new runs
    ok (b, { self1 with resharings := a })

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::resharings_left]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.resharings_left
  (self : participant.Participant) (key_share1 : Array Std.U8 64#usize)
  (new : Array Std.U8 64#usize) :
  Result (Array Std.U64 2#usize)
  := do
  resharing.approval.Approvals.left self.resharings key_share1 new

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::forget]: loop body 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.participant.Participant.forget_loop.body
  (runs : Slice participant.Run) (iter : core.ops.range.Range Std.Usize)
  (self : participant.Participant) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    participant.Participant) participant.Participant)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← Slice.index_usize runs i
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket participant.Run)
        participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
        self.waiting r
    ok (cont (iter1, { self with waiting := bm }))

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::forget]: loop 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.participant.Participant.forget_loop
  (iter : core.ops.range.Range Std.Usize) (self : participant.Participant)
  (runs : Slice participant.Run) :
  Result participant.Participant
  := do
  loop
    (fun (iter1, self1) => participant.Participant.forget_loop.body runs iter1
      self1)
    (iter, self)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::forget]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.forget
  (self : participant.Participant) (runs : Slice participant.Run) :
  Result participant.Participant
  := do
  let i := Slice.len runs
  participant.Participant.forget_loop { start := 0#usize, «end» := i } self
    runs

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::withdraw]: loop body 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.participant.Participant.withdraw_loop.body
  (bm : alloc.collections.btree.map.BTreeMap participant.Run (Array Std.U8
  64#usize) Global) (approval : Array Std.U8 64#usize)
  (chains : alloc.collections.btree.map.Iter participant.Run (participant.Run ×
  Std.Usize × (participant.host.Chain participant.runs.Done)))
  (gone : alloc.vec.Vec participant.Run) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter participant.Run
    (participant.Run × Std.Usize × (participant.host.Chain
    participant.runs.Done))) × (alloc.vec.Vec participant.Run)) (alloc.vec.Vec
    participant.Run))
  := do
  let (o, chains1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      chains
  match o with
  | none => ok (done gone)
  | some p =>
    let (run, _) := p
    let o1 ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket participant.Run)
        participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd bm
        run
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (core.cmp.PartialEqShared (Array.Insts.CoreCmpPartialEqArray 64#usize
        core.cmp.PartialEqU8)) o1 (some approval)
    if b
    then let gone1 ← alloc.vec.Vec.push gone run
         ok (cont (chains1, gone1))
    else ok (cont (chains1, gone))

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::withdraw]: loop 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.participant.Participant.withdraw_loop
  (chains : alloc.collections.btree.map.Iter participant.Run (participant.Run ×
  Std.Usize × (participant.host.Chain participant.runs.Done)))
  (bm : alloc.collections.btree.map.BTreeMap participant.Run (Array Std.U8
  64#usize) Global) (approval : Array Std.U8 64#usize)
  (gone : alloc.vec.Vec participant.Run) :
  Result (alloc.vec.Vec participant.Run)
  := do
  loop
    (fun (chains1, gone1) => participant.Participant.withdraw_loop.body bm
      approval chains1 gone1)
    (chains, gone)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::withdraw]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.withdraw
  (self : participant.Participant) (key_share1 : Array Std.U8 64#usize)
  (message : Slice Std.U8) :
  Result participant.Participant
  := do
  let s ← lift (Array.to_slice key_share1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, message ]))
  let approval ← hash.hash (Rust.toStr "approval") s1
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Array Std.U8 64#usize))
      (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd
      64#usize core.cmp.OrdU8) self.messages approval
  let chains ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.waiting
  let gone ←
    participant.Participant.withdraw_loop chains self.signings approval
      (alloc.vec.Vec.new participant.Run)
  let s2 := alloc.vec.Vec.deref gone
  participant.Participant.forget { self with messages := bm } s2

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::sound]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.sound
  (self : participant.Participant) :
  Result ((core.result.Result Unit End) × participant.Participant)
  := do
  let r ← guard.clear
  let b ← core.result.Result.is_err r
  let self1 ←
    if b
    then
      do
      let h ← participant.host.Host.fail self.host
      ok { self with host := h }
    else ok self
  let r1 ← participant.host.Host.sound self1.host
  let b1 ← core.result.Result.is_err r1
  if b1
  then
    let bm ←
      alloc.collections.btree.map.BTreeMapKVGlobal.new participant.Run
        (participant.Run × Std.Usize × (participant.host.Chain
        participant.runs.Done))
    let bm1 ←
      alloc.collections.btree.map.BTreeMapKVGlobal.new participant.Run
        batch.Ready
    ok (core.result.Result.Err End.Source,
      { self1 with waiting := bm, ready := bm1 })
  else ok (core.result.Result.Ok (), self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::party]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.party
  (self : participant.Participant) (committee : key_share.Committee) :
  Result (Option Std.U8)
  := do
  let v ← participant.host.Host.own_key self.host
  let s := alloc.vec.Vec.deref v
  key_share.Committee.party committee s

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::owns]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.owns
  (self : participant.Participant) (key_share1 : key_share.KeyShare) :
  Result Bool
  := do
  let o ← participant.Participant.party self key_share1.committee
  match o with
  | none => ok true
  | some party => ok (party = key_share1.party)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::read_key_share]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.read_key_share
  (self : participant.Participant) (committee : Array Std.U8 64#usize)
  («name» : Array Std.U8 64#usize) :
  Result (Option key_share.KeyShare)
  := do
  let o ← participant.host.Host.read self.host committee
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) val
    let s := alloc.vec.Vec.deref v
    key_share.KeyShare.read «name» s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      key_share.KeyShare residual

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::key_share]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.key_share
  (self : participant.Participant) (committee : Array Std.U8 64#usize)
  («name» : Array Std.U8 64#usize) :
  Result (Option key_share.KeyShare)
  := do
  let o ← participant.Participant.read_key_share self committee «name»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← participant.Participant.owns self val
    if b
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      key_share.KeyShare residual

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::admit]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.admit
  (self : participant.Participant) (task1 : task.Task) (new : Bool) :
  Result (Option (task.Task × Std.Usize × participant.Need × Bool))
  := do
  match task1.kind with
  | task.Kind.KeyGeneration =>
    if new
    then ok none
    else
      let committee ←
        key_share.Committee.Insts.CoreCloneClone.clone self.committee
      let i := alloc.vec.Vec.len task1.parties
      let i1 ← key_share.Committee.n committee
      let whole ← if i = i1
                  then ok (task1.attempts = 0#u8)
                  else ok false
      let o ← participant.Participant.party self committee
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let fits : Bool ←
          if whole
          then
            do
            let a ← key_share.Committee.hash committee
            participant.Participant.lacks self a
          else ok false
        let s := alloc.vec.Vec.deref task1.parties
        let o1 ← participant.place_of s val
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b ← task.Kind.is_batch task.Kind.KeyGeneration
          let planned : Bool ←
            if b
            then
              do
              let i2 ←
                core.convert.IntoFrom.into core.convert.FromUsizeU8
                  task1.attempts
              task.batch_attempts i2
            else ok true
          let k ← lift (UScalar.cast .Usize task1.k)
          let w ← lift (UScalar.cast .Usize task1.w)
          let least ← quorum.least_set committee
          let planned1 : Bool ←
            if planned
            then
              do
              let b1 ←
                core.cmp.PartialEq.ne.trait_default
                  task.Kind.Insts.CoreCmpPartialEqKind task.Kind.KeyGeneration
                  task.Kind.Packed
              if b1
              then ok true
              else
                let i2 := alloc.vec.Vec.len task1.parties
                let i3 ← key_share.Committee.f committee
                packed.shape.packs i2 i3 least k w
            else ok false
          let s1 := alloc.vec.Vec.deref task1.parties
          let b1 ← key_share.Committee.holds committee s1
          if b1
          then
            if planned1
            then
              let i2 := alloc.vec.Vec.len task1.parties
              let i3 ← key_share.Committee.f committee
              let i4 ← 2#usize * i3
              if i2 > i4
              then
                let fits1 : Bool ←
                  if fits
                  then
                    let i5 := alloc.vec.Vec.len task1.parties
                    if i5 >= least
                    then
                      do
                      let b2 ← task.Kind.is_batch task.Kind.KeyGeneration
                      if b2
                      then batch.carried task1 committee
                      else ok true
                    else ok false
                  else ok false
                let in_order : Bool ←
                  if fits1
                  then
                    do
                    let a ← key_share.Committee.hash committee
                    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                      task1.committee a
                  else ok false
                if in_order
                then
                  ok (some (task1, val1, participant.Need.Key committee,
                    self.key_generations > 0#u64))
                else
                  ok (some (task1, val1, participant.Need.Key committee,
                    false))
              else ok none
            else ok none
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (task.Task × Std.Usize × participant.Need × Bool) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (task.Task × Std.Usize × participant.Need × Bool) residual
  | task.Kind.Batch =>
    if new
    then ok none
    else
      let cf ←
        core.option.Option.Insts.CoreOpsTry_traitTry.branch task1.key_share
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o ← participant.Participant.key_share self task1.committee val
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a ← key_share.key_hash val1.key
          let fits ← task.Task.names task1 a
          let s := alloc.vec.Vec.deref task1.parties
          let o1 ← participant.place_of s val1.party
          let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let b ← task.Kind.is_batch task.Kind.Batch
            let planned : Bool ←
              if b
              then
                do
                let i ←
                  core.convert.IntoFrom.into core.convert.FromUsizeU8
                    task1.attempts
                task.batch_attempts i
              else ok true
            let k ← lift (UScalar.cast .Usize task1.k)
            let w ← lift (UScalar.cast .Usize task1.w)
            let least ← quorum.least_set val1.committee
            let planned1 : Bool ←
              if planned
              then
                do
                let b1 ←
                  core.cmp.PartialEq.ne.trait_default
                    task.Kind.Insts.CoreCmpPartialEqKind task.Kind.Batch
                    task.Kind.Packed
                if b1
                then ok true
                else
                  let i := alloc.vec.Vec.len task1.parties
                  let i1 ← key_share.Committee.f val1.committee
                  packed.shape.packs i i1 least k w
              else ok false
            let s1 := alloc.vec.Vec.deref task1.parties
            let b1 ← key_share.Committee.holds val1.committee s1
            if b1
            then
              if planned1
              then
                let i := alloc.vec.Vec.len task1.parties
                let i1 ← key_share.Committee.f val1.committee
                let i2 ← 2#usize * i1
                if i > i2
                then
                  let fits1 : Bool ←
                    if fits
                    then
                      let i3 := alloc.vec.Vec.len task1.parties
                      if i3 >= least
                      then
                        do
                        let b2 ← task.Kind.is_batch task.Kind.Batch
                        if b2
                        then batch.carried task1 val1.committee
                        else ok true
                      else ok false
                    else ok false
                  let in_order : Bool ←
                    if fits1
                    then
                      do
                      let a1 ← key_share.Committee.hash val1.committee
                      core.array.equality.PartialEqArray.eq
                        core.cmp.PartialEqU8 task1.committee a1
                    else ok false
                  if in_order
                  then
                    ok (some (task1, val2, participant.Need.Batch val1, true))
                  else
                    ok (some (task1, val2, participant.Need.Batch val1, false))
                else ok none
              else ok none
            else ok none
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (task.Task × Std.Usize × participant.Need × Bool) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (task.Task × Std.Usize × participant.Need × Bool) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (task.Task × Std.Usize × participant.Need × Bool) residual
  | task.Kind.Resharing =>
    if new
    then
      let o ← resharing.approval.Approvals.joined self.resharings task1
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o1 ← participant.Participant.party self val.new
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let pk ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global val.key
          let b ← resharing.approval.in_order task1 val.old val.new pk
          let fits : Bool ←
            if b
            then
              do
              let a ← key_share.Committee.hash val.new
              participant.Participant.lacks self a
            else ok false
          let i := alloc.vec.Vec.len task1.parties
          let i1 ← lift (UScalar.cast .Usize val1)
          let i2 ← i + i1
          let place ← i2 - 1#usize
          let b1 ← task.Kind.is_batch task.Kind.Resharing
          let planned : Bool ←
            if b1
            then
              do
              let i3 ←
                core.convert.IntoFrom.into core.convert.FromUsizeU8
                  task1.attempts
              task.batch_attempts i3
            else ok true
          let k ← lift (UScalar.cast .Usize task1.k)
          let w ← lift (UScalar.cast .Usize task1.w)
          let least ← quorum.least_set val.old
          let planned1 : Bool ←
            if planned
            then
              do
              let b2 ←
                core.cmp.PartialEq.ne.trait_default
                  task.Kind.Insts.CoreCmpPartialEqKind task.Kind.Resharing
                  task.Kind.Packed
              if b2
              then ok true
              else
                let i3 := alloc.vec.Vec.len task1.parties
                let i4 ← key_share.Committee.f val.old
                packed.shape.packs i3 i4 least k w
            else ok false
          let s := alloc.vec.Vec.deref task1.parties
          let b2 ← key_share.Committee.holds val.old s
          if b2
          then
            if planned1
            then
              let i3 := alloc.vec.Vec.len task1.parties
              let i4 ← key_share.Committee.f val.old
              let i5 ← 2#usize * i4
              if i3 > i5
              then
                let fits1 : Bool ←
                  if fits
                  then
                    let i6 := alloc.vec.Vec.len task1.parties
                    if i6 >= least
                    then
                      do
                      let b3 ← task.Kind.is_batch task.Kind.Resharing
                      if b3
                      then batch.carried task1 val.old
                      else ok true
                    else ok false
                  else ok false
                let in_order : Bool ←
                  if fits1
                  then
                    do
                    let a ← key_share.Committee.hash val.old
                    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                      task1.committee a
                  else ok false
                let i6 ←
                  resharing.approval.Approvals.runs self.resharings task1 true
                if in_order
                then
                  ok (some (task1, place, participant.Need.Join val, i6 >
                    0#u64))
                else ok (some (task1, place, participant.Need.Join val, false))
              else ok none
            else ok none
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (task.Task × Std.Usize × participant.Need × Bool) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (task.Task × Std.Usize × participant.Need × Bool) residual
    else
      let cf ←
        core.option.Option.Insts.CoreOpsTry_traitTry.branch task1.key_share
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o ← participant.Participant.key_share self task1.committee val
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let o1 ←
            resharing.approval.Approvals.reshared_to self.resharings task1
          let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let o2 ← participant.Participant.party self val1.committee
            let own ←
              core.option.Option.Insts.CoreCmpPartialEqOption.eq
                core.cmp.PartialEqU8 o2 (some val1.party)
            let fits : Bool ←
              if own
              then
                resharing.approval.in_order task1 val1.committee val2 val1.key
              else ok false
            let s := alloc.vec.Vec.deref task1.parties
            let o3 ← participant.place_of s val1.party
            let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let b ← task.Kind.is_batch task.Kind.Resharing
              let planned : Bool ←
                if b
                then
                  do
                  let i ←
                    core.convert.IntoFrom.into core.convert.FromUsizeU8
                      task1.attempts
                  task.batch_attempts i
                else ok true
              let k ← lift (UScalar.cast .Usize task1.k)
              let w ← lift (UScalar.cast .Usize task1.w)
              let least ← quorum.least_set val1.committee
              let planned1 : Bool ←
                if planned
                then
                  do
                  let b1 ←
                    core.cmp.PartialEq.ne.trait_default
                      task.Kind.Insts.CoreCmpPartialEqKind task.Kind.Resharing
                      task.Kind.Packed
                  if b1
                  then ok true
                  else
                    let i := alloc.vec.Vec.len task1.parties
                    let i1 ← key_share.Committee.f val1.committee
                    packed.shape.packs i i1 least k w
                else ok false
              let s1 := alloc.vec.Vec.deref task1.parties
              let b1 ← key_share.Committee.holds val1.committee s1
              if b1
              then
                if planned1
                then
                  let i := alloc.vec.Vec.len task1.parties
                  let i1 ← key_share.Committee.f val1.committee
                  let i2 ← 2#usize * i1
                  if i > i2
                  then
                    let fits1 : Bool ←
                      if fits
                      then
                        let i3 := alloc.vec.Vec.len task1.parties
                        if i3 >= least
                        then
                          do
                          let b2 ← task.Kind.is_batch task.Kind.Resharing
                          if b2
                          then batch.carried task1 val1.committee
                          else ok true
                        else ok false
                      else ok false
                    let in_order : Bool ←
                      if fits1
                      then
                        do
                        let a ← key_share.Committee.hash val1.committee
                        core.array.equality.PartialEqArray.eq
                          core.cmp.PartialEqU8 task1.committee a
                      else ok false
                    let i3 ←
                      resharing.approval.Approvals.runs self.resharings task1
                        false
                    if in_order
                    then
                      ok (some (task1, val3, participant.Need.Reshare val1
                        val2, i3 > 0#u64))
                    else
                      ok (some (task1, val3, participant.Need.Reshare val1
                        val2, false))
                  else ok none
                else ok none
              else ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                (task.Task × Std.Usize × participant.Need × Bool) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (task.Task × Std.Usize × participant.Need × Bool) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (task.Task × Std.Usize × participant.Need × Bool) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (task.Task × Std.Usize × participant.Need × Bool) residual
  | task.Kind.Packed =>
    if new
    then ok none
    else
      let cf ←
        core.option.Option.Insts.CoreOpsTry_traitTry.branch task1.key_share
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o ← participant.Participant.key_share self task1.committee val
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a ← key_share.key_hash val1.key
          let fits ← task.Task.names task1 a
          let s := alloc.vec.Vec.deref task1.parties
          let o1 ← participant.place_of s val1.party
          let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let b ← task.Kind.is_batch task.Kind.Packed
            let planned : Bool ←
              if b
              then
                do
                let i ←
                  core.convert.IntoFrom.into core.convert.FromUsizeU8
                    task1.attempts
                task.batch_attempts i
              else ok true
            let k ← lift (UScalar.cast .Usize task1.k)
            let w ← lift (UScalar.cast .Usize task1.w)
            let least ← quorum.least_set val1.committee
            let planned1 : Bool ←
              if planned
              then
                do
                let b1 ←
                  core.cmp.PartialEq.ne.trait_default
                    task.Kind.Insts.CoreCmpPartialEqKind task.Kind.Packed
                    task.Kind.Packed
                if b1
                then ok true
                else
                  let i := alloc.vec.Vec.len task1.parties
                  let i1 ← key_share.Committee.f val1.committee
                  packed.shape.packs i i1 least k w
              else ok false
            let s1 := alloc.vec.Vec.deref task1.parties
            let b1 ← key_share.Committee.holds val1.committee s1
            if b1
            then
              if planned1
              then
                let i := alloc.vec.Vec.len task1.parties
                let i1 ← key_share.Committee.f val1.committee
                let i2 ← 2#usize * i1
                if i > i2
                then
                  let fits1 : Bool ←
                    if fits
                    then
                      let i3 := alloc.vec.Vec.len task1.parties
                      if i3 >= least
                      then
                        do
                        let b2 ← task.Kind.is_batch task.Kind.Packed
                        if b2
                        then batch.carried task1 val1.committee
                        else ok true
                      else ok false
                    else ok false
                  let in_order : Bool ←
                    if fits1
                    then
                      do
                      let a1 ← key_share.Committee.hash val1.committee
                      core.array.equality.PartialEqArray.eq
                        core.cmp.PartialEqU8 task1.committee a1
                    else ok false
                  if in_order
                  then
                    ok (some (task1, val2, participant.Need.Batch val1, true))
                  else
                    ok (some (task1, val2, participant.Need.Batch val1, false))
                else ok none
              else ok none
            else ok none
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (task.Task × Std.Usize × participant.Need × Bool) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (task.Task × Std.Usize × participant.Need × Bool) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (task.Task × Std.Usize × participant.Need × Bool) residual

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::spend]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.spend
  (self : participant.Participant) (task1 : task.Task) (new : Bool) :
  Result participant.Participant
  := do
  match task1.kind with
  | task.Kind.KeyGeneration =>
    let i ← lift (core.num.U64.saturating_sub self.key_generations 1#u64)
    ok { self with key_generations := i }
  | task.Kind.Batch => ok self
  | task.Kind.Resharing =>
    let a ← resharing.approval.Approvals.spend self.resharings task1 new
    ok { self with resharings := a }
  | task.Kind.Packed => ok self

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::drop_steps]: loop body 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.participant.Participant.drop_steps_loop.body
  (run : participant.Run)
  (chains : alloc.collections.btree.map.Iter participant.Run (participant.Run ×
  Std.Usize × (participant.host.Chain participant.runs.Done)))
  (gone : alloc.vec.Vec participant.Run) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter participant.Run
    (participant.Run × Std.Usize × (participant.host.Chain
    participant.runs.Done))) × (alloc.vec.Vec participant.Run)) (alloc.vec.Vec
    participant.Run))
  := do
  let (o, chains1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      chains
  match o with
  | none => ok (done gone)
  | some p =>
    let (chain, (owner, _, _)) := p
    let b ← participant.Run.Insts.CoreCmpPartialEqRun.eq chain run
    if b
    then let gone1 ← alloc.vec.Vec.push gone chain
         ok (cont (chains1, gone1))
    else
      let b1 ← participant.Run.Insts.CoreCmpPartialEqRun.eq owner run
      if b1
      then let gone1 ← alloc.vec.Vec.push gone chain
           ok (cont (chains1, gone1))
      else ok (cont (chains1, gone))

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::drop_steps]: loop 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.participant.Participant.drop_steps_loop
  (chains : alloc.collections.btree.map.Iter participant.Run (participant.Run ×
  Std.Usize × (participant.host.Chain participant.runs.Done)))
  (run : participant.Run) (gone : alloc.vec.Vec participant.Run) :
  Result (alloc.vec.Vec participant.Run)
  := do
  loop
    (fun (chains1, gone1) => participant.Participant.drop_steps_loop.body run
      chains1 gone1)
    (chains, gone)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::drop_steps]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.drop_steps
  (self : participant.Participant) (run : participant.Run) :
  Result participant.Participant
  := do
  let chains ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.waiting
  let gone ←
    participant.Participant.drop_steps_loop chains run (alloc.vec.Vec.new
      participant.Run)
  let s := alloc.vec.Vec.deref gone
  let self1 ← participant.Participant.forget self s
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket participant.Run)
      participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
      self1.ready run
  ok { self1 with ready := bm }

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::advance]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.advance
  (self : participant.Participant) (run : participant.Run)
  (owner : participant.Run)
  (steps : participant.host.Chain participant.runs.Done) (next : Std.Usize)
  (got : Option (Option link.Reply)) :
  Result ((core.result.Result participant.Step End) × participant.Participant)
  := do
  let (r, self1) ← participant.Participant.sound self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (stand, steps1, h) ← participant.host.Chain.run steps self1.host got
    let (o, steps2) ← participant.host.Chain.left steps1
    let (h1, steps3, left) ←
      match o with
      | none => ok (h, steps2, none)
      | some o1 =>
        do
        let o2 ←
          match o1 with
          | none => ok none
          | some left1 =>
            do
            let s ←
              secret.Secret.new
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) left1
            ok (some s)
        ok (h, steps2, o2)
    let (stand1, b) ←
      match stand with
      | core.result.Result.Ok _ => ok (stand, false)
      | core.result.Result.Err e =>
        do
        let b1 : Bool ←
          match e with
          | End.Failed _ => ok false
          | End.FewCandidates => ok false
          | End.Disk => ok false
          | End.Source => ok true
          | End.BadMessage => ok false
          | End.NoRun => ok false
          | End.Disclosed => ok false
        ok (stand, b1)
    let h2 ← if b
             then participant.host.Host.fail h1
             else ok h1
    let (r1, self2) ← participant.Participant.sound { self1 with host := h2 }
    match r1 with
    | core.result.Result.Ok _ =>
      let b1 ← core.result.Result.is_err stand1
      let self3 ←
        if b1
        then participant.Participant.drop_steps self2 owner
        else ok self2
      match stand1 with
      | core.result.Result.Ok _ =>
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          match val with
          | link.line.Stand.Waiting message =>
            let (_, bm) ←
              alloc.collections.btree.map.BTreeMap.insert
                core.core.clone.CloneGlobal participant.Run.Insts.CoreCmpOrd
                self3.waiting run (owner, next, steps3)
            match message with
            | none =>
              ok (core.result.Result.Ok participant.Step.Listen,
                { self3 with waiting := bm })
            | some message1 =>
              ok (core.result.Result.Ok (participant.Step.Send message1),
                { self3 with waiting := bm })
          | link.line.Stand.Done d =>
            match d with
            | participant.runs.Done.Key report =>
              let self4 ← participant.Participant.drop_steps self3 owner
              ok (core.result.Result.Ok (participant.Step.Report report),
                self4)
            | participant.runs.Done.Batch ready =>
              let (_, bm) ←
                alloc.collections.btree.map.BTreeMap.insert
                  core.core.clone.CloneGlobal participant.Run.Insts.CoreCmpOrd
                  self3.ready run ready
              ok (core.result.Result.Ok participant.Step.Ready,
                { self3 with ready := bm })
            | participant.runs.Done.Signing last =>
              match last with
              | none =>
                ok (core.result.Result.Ok participant.Step.Rejected, self3)
              | some last1 =>
                ok (core.result.Result.Ok (participant.Step.Last last1), self3)
            | participant.runs.Done.Reshared last =>
              let self4 ← participant.Participant.drop_steps self3 owner
              ok (core.result.Result.Ok (participant.Step.Reshared last),
                self4)
            | participant.runs.Done.Helped last =>
              let self4 ← participant.Participant.drop_steps self3 owner
              ok (core.result.Result.Ok (participant.Step.Last last), self4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              participant.Step (core.convert.FromSame End) residual
          ok (r2, self3)
      | core.result.Result.Err e =>
        match left with
        | none =>
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            match val with
            | link.line.Stand.Waiting message =>
              let (_, bm) ←
                alloc.collections.btree.map.BTreeMap.insert
                  core.core.clone.CloneGlobal participant.Run.Insts.CoreCmpOrd
                  self3.waiting run (owner, next, steps3)
              match message with
              | none =>
                ok (core.result.Result.Ok participant.Step.Listen,
                  { self3 with waiting := bm })
              | some message1 =>
                ok (core.result.Result.Ok (participant.Step.Send message1),
                  { self3 with waiting := bm })
            | link.line.Stand.Done d =>
              match d with
              | participant.runs.Done.Key report =>
                let self4 ← participant.Participant.drop_steps self3 owner
                ok (core.result.Result.Ok (participant.Step.Report report),
                  self4)
              | participant.runs.Done.Batch ready =>
                let (_, bm) ←
                  alloc.collections.btree.map.BTreeMap.insert
                    core.core.clone.CloneGlobal
                    participant.Run.Insts.CoreCmpOrd self3.ready run ready
                ok (core.result.Result.Ok participant.Step.Ready,
                  { self3 with ready := bm })
              | participant.runs.Done.Signing last =>
                match last with
                | none =>
                  ok (core.result.Result.Ok participant.Step.Rejected, self3)
                | some last1 =>
                  ok (core.result.Result.Ok (participant.Step.Last last1),
                    self3)
              | participant.runs.Done.Reshared last =>
                let self4 ← participant.Participant.drop_steps self3 owner
                ok (core.result.Result.Ok (participant.Step.Reshared last),
                  self4)
              | participant.runs.Done.Helped last =>
                let self4 ← participant.Participant.drop_steps self3 owner
                ok (core.result.Result.Ok (participant.Step.Last last), self4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                participant.Step (core.convert.FromSame End) residual
            ok (r2, self3)
        | some left1 =>
          match e with
          | End.Failed t =>
            match t with
            | Test.TaskForm =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.OwnEntry =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.Encoding =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.EchoTag =>
              core.mem.drop steps3
              let (v, _) ←
                secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) left1
              let (left2, _) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
              let b2 ← End.Insts.CoreCmpPartialEqEnd.eq e End.Disclosed
              if b2
              then
                ok (core.result.Result.Ok (participant.Step.Last left2), self3)
              else
                ok (core.result.Result.Ok (participant.Step.Complaint left2),
                  self3)
            | Test.SquareOrBit =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.KemInput =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.FreeName =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.FreshAttempts =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.CoinDegree =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.CoinRange =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.Products =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.SharesModQ =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.KeySize =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.DealtDegree =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.OpenedDegree =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.ResharedRows =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.AuditedRounding =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.EndAllowed =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
            | Test.StreamLeft =>
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                match val with
                | link.line.Stand.Waiting message =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.waiting run
                      (owner, next, steps3)
                  match message with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Listen,
                      { self3 with waiting := bm })
                  | some message1 =>
                    ok (core.result.Result.Ok (participant.Step.Send message1),
                      { self3 with waiting := bm })
                | link.line.Stand.Done d =>
                  match d with
                  | participant.runs.Done.Key report =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Report report),
                      self4)
                  | participant.runs.Done.Batch ready =>
                    let (_, bm) ←
                      alloc.collections.btree.map.BTreeMap.insert
                        core.core.clone.CloneGlobal
                        participant.Run.Insts.CoreCmpOrd self3.ready run ready
                    ok (core.result.Result.Ok participant.Step.Ready,
                      { self3 with ready := bm })
                  | participant.runs.Done.Signing last =>
                    match last with
                    | none =>
                      ok (core.result.Result.Ok participant.Step.Rejected,
                        self3)
                    | some last1 =>
                      ok (core.result.Result.Ok (participant.Step.Last last1),
                        self3)
                  | participant.runs.Done.Reshared last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Reshared last),
                      self4)
                  | participant.runs.Done.Helped last =>
                    let self4 ← participant.Participant.drop_steps self3 owner
                    ok (core.result.Result.Ok (participant.Step.Last last),
                      self4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    participant.Step (core.convert.FromSame End) residual
                ok (r2, self3)
          | End.FewCandidates =>
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              match val with
              | link.line.Stand.Waiting message =>
                let (_, bm) ←
                  alloc.collections.btree.map.BTreeMap.insert
                    core.core.clone.CloneGlobal
                    participant.Run.Insts.CoreCmpOrd self3.waiting run (owner,
                    next, steps3)
                match message with
                | none =>
                  ok (core.result.Result.Ok participant.Step.Listen,
                    { self3 with waiting := bm })
                | some message1 =>
                  ok (core.result.Result.Ok (participant.Step.Send message1),
                    { self3 with waiting := bm })
              | link.line.Stand.Done d =>
                match d with
                | participant.runs.Done.Key report =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Report report),
                    self4)
                | participant.runs.Done.Batch ready =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.ready run ready
                  ok (core.result.Result.Ok participant.Step.Ready,
                    { self3 with ready := bm })
                | participant.runs.Done.Signing last =>
                  match last with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Rejected, self3)
                  | some last1 =>
                    ok (core.result.Result.Ok (participant.Step.Last last1),
                      self3)
                | participant.runs.Done.Reshared last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Reshared last),
                    self4)
                | participant.runs.Done.Helped last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Last last),
                    self4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  participant.Step (core.convert.FromSame End) residual
              ok (r2, self3)
          | End.Disk =>
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              match val with
              | link.line.Stand.Waiting message =>
                let (_, bm) ←
                  alloc.collections.btree.map.BTreeMap.insert
                    core.core.clone.CloneGlobal
                    participant.Run.Insts.CoreCmpOrd self3.waiting run (owner,
                    next, steps3)
                match message with
                | none =>
                  ok (core.result.Result.Ok participant.Step.Listen,
                    { self3 with waiting := bm })
                | some message1 =>
                  ok (core.result.Result.Ok (participant.Step.Send message1),
                    { self3 with waiting := bm })
              | link.line.Stand.Done d =>
                match d with
                | participant.runs.Done.Key report =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Report report),
                    self4)
                | participant.runs.Done.Batch ready =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.ready run ready
                  ok (core.result.Result.Ok participant.Step.Ready,
                    { self3 with ready := bm })
                | participant.runs.Done.Signing last =>
                  match last with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Rejected, self3)
                  | some last1 =>
                    ok (core.result.Result.Ok (participant.Step.Last last1),
                      self3)
                | participant.runs.Done.Reshared last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Reshared last),
                    self4)
                | participant.runs.Done.Helped last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Last last),
                    self4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  participant.Step (core.convert.FromSame End) residual
              ok (r2, self3)
          | End.Source =>
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              match val with
              | link.line.Stand.Waiting message =>
                let (_, bm) ←
                  alloc.collections.btree.map.BTreeMap.insert
                    core.core.clone.CloneGlobal
                    participant.Run.Insts.CoreCmpOrd self3.waiting run (owner,
                    next, steps3)
                match message with
                | none =>
                  ok (core.result.Result.Ok participant.Step.Listen,
                    { self3 with waiting := bm })
                | some message1 =>
                  ok (core.result.Result.Ok (participant.Step.Send message1),
                    { self3 with waiting := bm })
              | link.line.Stand.Done d =>
                match d with
                | participant.runs.Done.Key report =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Report report),
                    self4)
                | participant.runs.Done.Batch ready =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.ready run ready
                  ok (core.result.Result.Ok participant.Step.Ready,
                    { self3 with ready := bm })
                | participant.runs.Done.Signing last =>
                  match last with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Rejected, self3)
                  | some last1 =>
                    ok (core.result.Result.Ok (participant.Step.Last last1),
                      self3)
                | participant.runs.Done.Reshared last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Reshared last),
                    self4)
                | participant.runs.Done.Helped last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Last last),
                    self4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  participant.Step (core.convert.FromSame End) residual
              ok (r2, self3)
          | End.BadMessage =>
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              match val with
              | link.line.Stand.Waiting message =>
                let (_, bm) ←
                  alloc.collections.btree.map.BTreeMap.insert
                    core.core.clone.CloneGlobal
                    participant.Run.Insts.CoreCmpOrd self3.waiting run (owner,
                    next, steps3)
                match message with
                | none =>
                  ok (core.result.Result.Ok participant.Step.Listen,
                    { self3 with waiting := bm })
                | some message1 =>
                  ok (core.result.Result.Ok (participant.Step.Send message1),
                    { self3 with waiting := bm })
              | link.line.Stand.Done d =>
                match d with
                | participant.runs.Done.Key report =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Report report),
                    self4)
                | participant.runs.Done.Batch ready =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.ready run ready
                  ok (core.result.Result.Ok participant.Step.Ready,
                    { self3 with ready := bm })
                | participant.runs.Done.Signing last =>
                  match last with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Rejected, self3)
                  | some last1 =>
                    ok (core.result.Result.Ok (participant.Step.Last last1),
                      self3)
                | participant.runs.Done.Reshared last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Reshared last),
                    self4)
                | participant.runs.Done.Helped last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Last last),
                    self4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  participant.Step (core.convert.FromSame End) residual
              ok (r2, self3)
          | End.NoRun =>
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              match val with
              | link.line.Stand.Waiting message =>
                let (_, bm) ←
                  alloc.collections.btree.map.BTreeMap.insert
                    core.core.clone.CloneGlobal
                    participant.Run.Insts.CoreCmpOrd self3.waiting run (owner,
                    next, steps3)
                match message with
                | none =>
                  ok (core.result.Result.Ok participant.Step.Listen,
                    { self3 with waiting := bm })
                | some message1 =>
                  ok (core.result.Result.Ok (participant.Step.Send message1),
                    { self3 with waiting := bm })
              | link.line.Stand.Done d =>
                match d with
                | participant.runs.Done.Key report =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Report report),
                    self4)
                | participant.runs.Done.Batch ready =>
                  let (_, bm) ←
                    alloc.collections.btree.map.BTreeMap.insert
                      core.core.clone.CloneGlobal
                      participant.Run.Insts.CoreCmpOrd self3.ready run ready
                  ok (core.result.Result.Ok participant.Step.Ready,
                    { self3 with ready := bm })
                | participant.runs.Done.Signing last =>
                  match last with
                  | none =>
                    ok (core.result.Result.Ok participant.Step.Rejected, self3)
                  | some last1 =>
                    ok (core.result.Result.Ok (participant.Step.Last last1),
                      self3)
                | participant.runs.Done.Reshared last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Reshared last),
                    self4)
                | participant.runs.Done.Helped last =>
                  let self4 ← participant.Participant.drop_steps self3 owner
                  ok (core.result.Result.Ok (participant.Step.Last last),
                    self4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  participant.Step (core.convert.FromSame End) residual
              ok (r2, self3)
          | End.Disclosed =>
            core.mem.drop steps3
            let (v, _) ←
              secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) left1
            let (left2, _) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
            let b2 ←
              End.Insts.CoreCmpPartialEqEnd.eq End.Disclosed End.Disclosed
            if b2
            then
              ok (core.result.Result.Ok (participant.Step.Last left2), self3)
            else
              ok (core.result.Result.Ok (participant.Step.Complaint left2),
                self3)
    | core.result.Result.Err «end» =>
      match stand1 with
      | core.result.Result.Ok s =>
        match s with
        | link.line.Stand.Waiting o1 =>
          match o1 with
          | none => ok (core.result.Result.Err «end», self2)
          | some held =>
            let s1 ←
              secret.Secret.new
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) held
            core.mem.drop s1
            ok (core.result.Result.Err «end», self2)
        | link.line.Stand.Done d =>
          match d with
          | participant.runs.Done.Key _ =>
            ok (core.result.Result.Err «end», self2)
          | participant.runs.Done.Batch _ =>
            ok (core.result.Result.Err «end», self2)
          | participant.runs.Done.Signing o1 =>
            match o1 with
            | none => ok (core.result.Result.Err «end», self2)
            | some held =>
              let s1 ←
                secret.Secret.new
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) held
              core.mem.drop s1
              ok (core.result.Result.Err «end», self2)
          | participant.runs.Done.Reshared held =>
            let s1 ←
              secret.Secret.new
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) held
            core.mem.drop s1
            ok (core.result.Result.Err «end», self2)
          | participant.runs.Done.Helped held =>
            let s1 ←
              secret.Secret.new
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) held
            core.mem.drop s1
            ok (core.result.Result.Err «end», self2)
      | core.result.Result.Err _ => ok (core.result.Result.Err «end», self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        participant.Step (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::begin]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.begin
  (self : participant.Participant) (batch1 : Option participant.Run)
  (steps : participant.host.Chain participant.runs.Done) :
  Result ((core.result.Result (participant.Run × participant.Step) End) ×
    participant.Participant)
  := do
  let i ← self.started + 1#u64
  let r ← lift (core.option.Option.unwrap_or batch1 i)
  let (r1, self1) ←
    participant.Participant.advance { self with started := i } i r steps
      1#usize none
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (i, val), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (participant.Run × participant.Step) (core.convert.FromSame End)
        residual
    ok (r2, self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::build]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.build
  (self : participant.Participant) (task1 : task.Task) (place : Std.Usize)
  (need : participant.Need) :
  Result ((core.result.Result (participant.Run × (alloc.vec.Vec Std.U8)) End) ×
    participant.Participant)
  := do
  let duty ←
    match need with
    | participant.Need.Key committee =>
      ok (participant.runs.Duty.Key task1 place committee)
    | participant.Need.Batch key_share1 =>
      ok (participant.runs.Duty.Batch task1 place key_share1)
    | participant.Need.Reshare key_share1 new =>
      ok (participant.runs.Duty.Reshare task1 place key_share1 new)
    | participant.Need.Join joining =>
      ok (participant.runs.Duty.Join task1 place joining)
  let chain ← participant.host.ChainDone.new self.host duty
  let (r, self1) ← participant.Participant.begin self none chain
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (run, s) := val
    match s with
    | participant.Step.Send message =>
      ok (core.result.Result.Ok (run, message), self1)
    | participant.Step.Report _ => fail panic
    | participant.Step.Ready => fail panic
    | participant.Step.Last _ => fail panic
    | participant.Step.Rejected => fail panic
    | participant.Step.Complaint _ => fail panic
    | participant.Step.Listen => fail panic
    | participant.Step.Reshared _ => fail panic
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (participant.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame End)
        residual
    ok (r1, self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::open]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.open
  (self : participant.Participant) (task1 : Slice Std.U8) (new : Bool) :
  Result ((core.result.Result (participant.Run × (alloc.vec.Vec Std.U8)) End) ×
    participant.Participant)
  := do
  let (r, self1) ← participant.Participant.sound self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← task.Task.read task1
    let admitted ←
      match o with
      | none => ok none
      | some task2 => participant.Participant.admit self1 task2 new
    let (admitted1, in_order) ←
      match admitted with
      | none => ok (none, false)
      | some admitted2 =>
        let (_, _, _, in_order1) := admitted2
        ok (admitted, in_order1)
    let r1 ← check Test.TaskForm in_order
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← core.option.Option.ok_or admitted1 End.NoRun
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (task2, place, need, _) := val
        let self2 ← participant.Participant.spend self1 task2 new
        participant.Participant.build self2 task2 place need
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (participant.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            End) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (participant.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          End) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (participant.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame End)
        residual
    ok (r1, self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::start]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.start
  (self : participant.Participant) (task1 : Slice Std.U8) :
  Result ((core.result.Result (participant.Run × (alloc.vec.Vec Std.U8)) End) ×
    participant.Participant)
  := do
  participant.Participant.open self task1 false

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::join]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.join
  (self : participant.Participant) (task1 : Slice Std.U8) :
  Result ((core.result.Result (participant.Run × (alloc.vec.Vec Std.U8)) End) ×
    participant.Participant)
  := do
  participant.Participant.open self task1 true

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::batch]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.batch
  (self : participant.Participant) (run : participant.Run) (rid : Slice Std.U8)
  :
  Result (Option batch.Ready)
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket participant.Run)
      participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
      self.ready run
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8
        val.base.rid rid
    if b
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      batch.Ready residual

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::asked]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.asked
  (self : participant.Participant) (batch1 : participant.Run)
  (request : Slice Std.U8) :
  Result (Option ((Array Std.U8 64#usize) × (Slice Std.U8)))
  := do
  let o ← hash.spans request 3#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) val
        0#usize
    let rid ← hash.Span.of s request
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) val
        2#usize
    let message ← hash.Span.of s1 request
    let o1 ← participant.Participant.batch self batch1 rid
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (some (val1.key_share, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((Array Std.U8 64#usize) × (Slice Std.U8)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U8 64#usize) × (Slice Std.U8)) residual

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::attempts_left]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.attempts_left
  (self : participant.Participant) (batch1 : participant.Run) :
  Result Std.Usize
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket participant.Run)
      participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
      self.ready batch1
  match o with
  | none => ok 0#usize
  | some ready =>
    let v ← signing.Attempts.left ready.attempts
    ok (alloc.vec.Vec.len v)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::forget_signings]: loop body 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.participant.Participant.forget_signings_loop.body
  (runs : Slice participant.Run) (iter : core.ops.range.Range Std.Usize)
  (self : participant.Participant) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    participant.Participant) participant.Participant)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← Slice.index_usize runs i
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket participant.Run)
        participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
        self.signings r
    ok (cont (iter1, { self with signings := bm }))

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::forget_signings]: loop 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.participant.Participant.forget_signings_loop
  (iter : core.ops.range.Range Std.Usize) (self : participant.Participant)
  (runs : Slice participant.Run) :
  Result participant.Participant
  := do
  loop
    (fun (iter1, self1) => participant.Participant.forget_signings_loop.body
      runs iter1 self1)
    (iter, self)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::forget_signings]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.forget_signings
  (self : participant.Participant) (runs : Slice participant.Run) :
  Result participant.Participant
  := do
  let i := Slice.len runs
  participant.Participant.forget_signings_loop { start := 0#usize, «end» := i }
    self runs

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::prune_signings]: loop body 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.participant.Participant.prune_signings_loop.body
  (bm : alloc.collections.btree.map.BTreeMap participant.Run (participant.Run ×
  Std.Usize × (participant.host.Chain participant.runs.Done)) Global)
  (signings : alloc.collections.btree.map.Iter participant.Run (Array Std.U8
  64#usize)) (gone : alloc.vec.Vec participant.Run) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter participant.Run (Array
    Std.U8 64#usize)) × (alloc.vec.Vec participant.Run)) (alloc.vec.Vec
    participant.Run))
  := do
  let (o, signings1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      signings
  match o with
  | none => ok (done gone)
  | some p =>
    let (run, _) := p
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket
        participant.Run) participant.Run.Insts.CoreCmpOrd
        participant.Run.Insts.CoreCmpOrd bm run
    if b
    then ok (cont (signings1, gone))
    else let gone1 ← alloc.vec.Vec.push gone run
         ok (cont (signings1, gone1))

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::prune_signings]: loop 0:
    Source: 'moulin/majority-full/src/participant.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.participant.Participant.prune_signings_loop
  (signings : alloc.collections.btree.map.Iter participant.Run (Array Std.U8
  64#usize))
  (bm : alloc.collections.btree.map.BTreeMap participant.Run (participant.Run ×
  Std.Usize × (participant.host.Chain participant.runs.Done)) Global)
  (gone : alloc.vec.Vec participant.Run) :
  Result (alloc.vec.Vec participant.Run)
  := do
  loop
    (fun (signings1, gone1) => participant.Participant.prune_signings_loop.body
      bm signings1 gone1)
    (signings, gone)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::prune_signings]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.prune_signings
  (self : participant.Participant) : Result participant.Participant := do
  let signings ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.signings
  let gone ←
    participant.Participant.prune_signings_loop signings self.waiting
      (alloc.vec.Vec.new participant.Run)
  let s := alloc.vec.Vec.deref gone
  participant.Participant.forget_signings self s

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::open_signing]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.open_signing
  (self : participant.Participant) (batch1 : participant.Run)
  (request : Slice Std.U8) :
  Result ((core.result.Result (participant.Run × participant.Step) End) ×
    participant.Participant)
  := do
  let o ← hash.spans request 3#usize
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) val
        0#usize
    let rid ← hash.Span.of s request
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) val
        1#usize
    let attempts ← hash.Span.of s1 request
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) val
        2#usize
    let message ← hash.Span.of s2 request
    let (o1, get_mut_back) ←
      alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket participant.Run)
        participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
        self.ready batch1
    match o1 with
    | none =>
      let bm := get_mut_back none
      ok (core.result.Result.Err End.NoRun, { self with ready := bm })
    | some ready =>
      let b ←
        Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8
          ready.base.rid rid
      if b
      then
        let s3 ← lift (Array.to_slice ready.key_share)
        let s4 ← lift (Array.to_slice (Array.make 2#usize [ s3, message ]))
        let approval ← hash.hash (Rust.toStr "approval") s4
        let approved ←
          alloc.collections.btree.map.BTreeMap.contains_key
            core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Array
            Std.U8 64#usize)) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
            (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) self.messages
            approval
        let (r1, a) ←
          signing.Attempts.take ready.attempts approved attempts message
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b1 ← link.Base.signing ready.base attempts message
          let bm := get_mut_back (some { ready with attempts := a })
          let c ←
            participant.host.ChainDone.new self.host
              (participant.runs.Duty.Signing b1 val1)
          let (r2, self1) ←
            participant.Participant.begin { self with ready := bm } (some
              batch1) c
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r3, _) := val2
            let (_, bm1) ←
              alloc.collections.btree.map.BTreeMap.insert
                core.core.clone.CloneGlobal participant.Run.Insts.CoreCmpOrd
                self1.signings r3 approval
            let self2 ←
              participant.Participant.prune_signings
                { self1 with signings := bm1 }
            ok (core.result.Result.Ok val2, self2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (participant.Run × participant.Step) (core.convert.FromSame
                End) residual
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (participant.Run × participant.Step) (core.convert.FromSame End)
              residual
          let bm := get_mut_back (some { ready with attempts := a })
          ok (r2, { self with ready := bm })
      else
        let bm := get_mut_back o1
        ok (core.result.Result.Err End.NoRun, { self with ready := bm })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (participant.Run × participant.Step) (core.convert.FromSame End)
        residual
    ok (r1, self)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::signing]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.signing
  (self : participant.Participant) (batch1 : participant.Run)
  (request : Slice Std.U8) :
  Result ((core.result.Result (participant.Run × participant.Step) End) ×
    participant.Participant)
  := do
  let (r, self1) ← participant.Participant.sound self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    participant.Participant.open_signing self1 batch1 request
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (participant.Run × participant.Step) (core.convert.FromSame End)
        residual
    ok (r1, self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::step]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.step
  (self : participant.Participant) (run : participant.Run) (reply : link.Reply)
  :
  Result ((core.result.Result participant.Step End) × participant.Participant)
  := do
  let (r, self1) ← participant.Participant.sound self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket participant.Run)
        participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
        self1.waiting run
    match o with
    | none =>
      let (o1, bm) ←
        alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket participant.Run)
          participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
          self1.waiting run
      let r1 ← core.option.Option.ok_or o1 End.NoRun
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (owner, round, steps) := val
        let i ← round + 1#usize
        participant.Participant.advance { self1 with waiting := bm } run owner
          steps i (some (some reply))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            participant.Step (core.convert.FromSame End) residual
        ok (r2, { self1 with waiting := bm })
    | some waiting =>
      let (_, i, _) := waiting
      if i != reply.round
      then ok (core.result.Result.Err End.NoRun, self1)
      else
        let (o1, bm) ←
          alloc.collections.btree.map.BTreeMap.remove
            core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket
            participant.Run) participant.Run.Insts.CoreCmpOrd
            participant.Run.Insts.CoreCmpOrd self1.waiting run
        let r1 ← core.option.Option.ok_or o1 End.NoRun
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (owner, round, steps) := val
          let i1 ← round + 1#usize
          participant.Participant.advance { self1 with waiting := bm } run
            owner steps i1 (some (some reply))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              participant.Step (core.convert.FromSame End) residual
          ok (r2, { self1 with waiting := bm })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        participant.Step (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::disclose]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.disclose
  (self : participant.Participant) (run : participant.Run) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) End) ×
    participant.Participant)
  := do
  let (r, self1) ← participant.Participant.sound self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, bm) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket participant.Run)
        participant.Run.Insts.CoreCmpOrd participant.Run.Insts.CoreCmpOrd
        self1.waiting run
    let r1 ← core.option.Option.ok_or o End.NoRun
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (owner, round, steps) := val
      let (r2, self2) ←
        participant.Participant.advance { self1 with waiting := bm } run owner
          steps round (some none)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | participant.Step.Send _ => fail panic
        | participant.Step.Report _ => fail panic
        | participant.Step.Ready => fail panic
        | participant.Step.Last disclosed =>
          ok (core.result.Result.Ok disclosed, self2)
        | participant.Step.Rejected => fail panic
        | participant.Step.Complaint _ => fail panic
        | participant.Step.Listen => fail panic
        | participant.Step.Reshared _ => fail panic
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
        ok (r3, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
      ok (r2, { self1 with waiting := bm })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::participant::{moulin_majority_full::participant::Participant}::end]:
    Source: 'moulin/majority-full/src/participant.rs' -/
def _root_.moulin_majority_full.participant.Participant.end
  (self : participant.Participant) (run : participant.Run) :
  Result participant.Participant
  := do
  participant.Participant.drop_steps self run

end moulin_majority_full
