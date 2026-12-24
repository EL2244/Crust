-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.PackedCommit
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Channel
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.CoordinatorRelay
import Rust.MoulinMajorityFull.Types.Identify
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::name]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Relay.name_loop.body
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Relay) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Relay)
    coordinator.Relay)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let i ← Slice.index_usize places k
    let i1 ← quorum.Quorum.point q i
    let v ← alloc.vec.Vec.push self.found.cheaters i1
    ok (cont (iter1, { self with found := { self.found with cheaters := v } }))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::name]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Relay.name_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Relay)
  (places : Slice Std.Usize) :
  Result coordinator.Relay
  := do
  loop
    (fun (iter1, self1) => coordinator.Relay.name_loop.body places iter1 self1)
    (iter, self)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::name]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.name
  (self : coordinator.Relay) (places : Slice Std.Usize) :
  Result coordinator.Relay
  := do
  let i := Slice.len places
  coordinator.Relay.name_loop { start := 0#usize, «end» := i } self places

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::misfit]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.misfit
  (self : coordinator.Relay) (misfit : identify.Misfit) :
  Result coordinator.Relay
  := do
  ok { self with found := { self.found with misfit := (some misfit) } }

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::schedule]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.schedule
  (self : coordinator.Relay) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (last : Bool) :
  Result ((core.result.Result link.received.Received End) × coordinator.Relay)
  := do
  let v ← alloc.vec.CloneVec.clone wire.Field.Insts.CoreCloneClone fields
  let (r, c) ←
    coordinator.channel.Channel.trade self.channel
      { fields := v, data, last, logged := self.logged, kept := self.kept }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ←
      alloc.sync.Arc.Insts.CoreCloneClone.clone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
    let r1 ← link.received.Received.of_coordinator fields val.common val.held a
    ok (core.result.Result.Ok r1, { self with channel := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.received.Received (core.convert.FromSame End) residual
    ok (r1, { self with channel := c })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::exchange_with]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.exchange_with
  (self : coordinator.Relay) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.received.Received End) × coordinator.Relay)
  := do
  let (r, self1) ← coordinator.Relay.schedule self fields data false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← link.received.Received.digest val self1.digest
    ok (core.result.Result.Ok val, { self1 with digest := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.received.Received (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::coordinator::{impl moulin_majority_full::prep::Running for moulin_majority_full::coordinator::Relay}::carry]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullPrepRunning.carry
  (self : coordinator.Relay) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result link.received.Received End) × coordinator.Relay)
  := do
  coordinator.Relay.exchange_with self fields data

/-- [moulin_majority_full::coordinator::{impl moulin_majority_full::prep::Running for moulin_majority_full::coordinator::Relay}::quorum]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullPrepRunning.quorum
  (self : coordinator.Relay) : Result (alloc.sync.Arc quorum.Quorum) := do
  ok self.quorum

/-- [moulin_majority_full::coordinator::{impl moulin_majority_full::prep::Running for moulin_majority_full::coordinator::Relay}::rid]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullPrepRunning.rid
  (self : coordinator.Relay) : Result (Array Std.U8 64#usize) := do
  ok self.rid

/-- Trait implementation: [moulin_majority_full::coordinator::{impl moulin_majority_full::prep::Running for moulin_majority_full::coordinator::Relay}]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[reducible]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullPrepRunning : prep.Running
  coordinator.Relay := {
  rid := coordinator.Relay.Insts.Moulin_majority_fullPrepRunning.rid
  quorum := coordinator.Relay.Insts.Moulin_majority_fullPrepRunning.quorum
  noted := prep.Running.noted.default
  link := prep.Running.link.default
  shared_deals := prep.Running.shared_deals.default
  revealed := prep.Running.revealed.default
  carry := coordinator.Relay.Insts.Moulin_majority_fullPrepRunning.carry
}

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::exchange]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.exchange
  (self : coordinator.Relay) (fields : alloc.vec.Vec wire.Field) :
  Result ((core.result.Result link.received.Received End) × coordinator.Relay)
  := do
  coordinator.Relay.exchange_with self fields (alloc.vec.Vec.new (alloc.vec.Vec
    Std.U8))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::commit]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.commit
  (self : coordinator.Relay) :
  Result ((core.result.Result Unit End) × coordinator.Relay)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let v ← packed.commit.committed q
  let (r, self1) ← coordinator.Relay.exchange { self with logged := false } v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
    let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq q1.kind task.Kind.Packed
    if b
    then
      let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
      let q3 ← packed.commit.kept q2
      let a ← alloc.sync.Arc.new q3
      ok (core.result.Result.Ok (), { self1 with quorum := a, kept := true })
    else ok (core.result.Result.Ok (), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::open]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.open
  (self : coordinator.Relay) (task1 : task.Task)
  (fields : alloc.vec.Vec wire.Field) :
  Result ((core.result.Result link.received.Received End) × coordinator.Relay)
  := do
  let b ← task.Kind.is_batch task1.kind
  let (r, self1) ←
    coordinator.Relay.schedule { self with logged := b } fields
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← link.received.Received.common val 0#usize
    let a ← task.Task.rid task1 s
    let a1 ← link.received.Received.digest val a
    ok (core.result.Result.Ok val, { self1 with rid := a, digest := a1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.received.Received (core.convert.FromSame End) residual
    ok (r1, self1)

/-- [moulin_majority_full::coordinator::nothing]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.nothing : Result plan.Finding := do
  ok
    {
      cheaters := (alloc.vec.Vec.new Std.U8),
      pairs := (alloc.vec.Vec.new (Std.U8 × Std.U8)),
      silent := (alloc.vec.Vec.new Std.U8),
      misfit := none
    }

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::new]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.new
  (channel : coordinator.channel.Channel)
  (quorum1 : alloc.sync.Arc quorum.Quorum) (rid : Array Std.U8 64#usize)
  (digest : Array Std.U8 64#usize) :
  Result coordinator.Relay
  := do
  let f ← coordinator.nothing
  ok
    {
      channel,
      quorum := quorum1,
      rid,
      digest,
      logged := false,
      kept := false,
      found := f
    }

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::last]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.last
  (self : coordinator.Relay) (fields : alloc.vec.Vec wire.Field) :
  Result ((core.result.Result link.received.Received End) × coordinator.Relay)
  := do
  coordinator.Relay.schedule self fields (alloc.vec.Vec.new (alloc.vec.Vec
    Std.U8)) true

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Relay}::leave]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.leave
  (self : coordinator.Relay) : Result coordinator.Relay := do
  let f ← coordinator.nothing
  let (found, f1) := core.mem.replace self.found f
  let c ← coordinator.channel.Channel.leave self.channel found
  ok { self with channel := c, found := f1 }

/-- [moulin_majority_full::coordinator::join]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.join
  (found : plan.Finding) (more : plan.Finding) : Result plan.Finding := do
  let s := alloc.vec.Vec.deref more.cheaters
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 found.cheaters s
  let b := core.option.Option.is_some more.misfit
  if b
  then ok { found with cheaters := v, misfit := more.misfit }
  else ok { found with cheaters := v }

end moulin_majority_full
