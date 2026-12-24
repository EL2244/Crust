-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Batch
import Rust.MoulinMajorityFull.Funs.Key
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Resharing
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Signing
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Batch
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.ParticipantRuns
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::participant::runs::link_of]:
    Source: 'moulin/majority-full/src/participant/runs.rs' -/
def _root_.moulin_majority_full.participant.runs.link_of
  (line : link.line.Line) (duty : participant.runs.Duty) :
  Result (core.result.Result link.Link End)
  := do
  match duty with
  | participant.runs.Duty.Key task1 place committee =>
    let q ← quorum.Quorum.of task1 committee none
    let a ← alloc.sync.Arc.new q
    let a1 ←
      alloc.sync.Arc.Insts.CoreDefaultDefault.default
        (secret.Secret.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes))
    let l ← link.Link.new line a place a1
    ok (core.result.Result.Ok l)
  | participant.runs.Duty.Batch task1 place key_share1 =>
    let q ← quorum.Quorum.of task1 key_share1.committee none
    let quorum1 ← alloc.sync.Arc.new q
    let a ←
      alloc.sync.Arc.Insts.CoreCloneClone.clone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone key_share1.keys
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
    let s ← link.placed a q1
    let keys ← alloc.sync.Arc.new s
    let l ← link.Link.new line quorum1 place keys
    ok (core.result.Result.Ok l)
  | participant.runs.Duty.Reshare task1 place key_share1 new =>
    let q ← quorum.Quorum.of task1 key_share1.committee (some new)
    let a ← alloc.sync.Arc.new q
    let a1 ←
      alloc.sync.Arc.Insts.CoreDefaultDefault.default
        (secret.Secret.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes))
    let l ← link.Link.new line a place a1
    ok (core.result.Result.Ok l)
  | participant.runs.Duty.Join task1 place joining =>
    let q ← quorum.Quorum.of task1 joining.old (some joining.new)
    let a ← alloc.sync.Arc.new q
    let a1 ←
      alloc.sync.Arc.Insts.CoreDefaultDefault.default
        (secret.Secret.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes))
    let l ← link.Link.new line a place a1
    ok (core.result.Result.Ok l)
  | participant.runs.Duty.Signing base _ =>
    let l ← link.Base.link base line
    ok (core.result.Result.Ok l)

/-- [moulin_majority_full::participant::runs::run]:
    Source: 'moulin/majority-full/src/participant/runs.rs' -/
def _root_.moulin_majority_full.participant.runs.run
  (link1 : link.Link) (duty : participant.runs.Duty) :
  Result ((core.result.Result participant.runs.Done End) × link.Link)
  := do
  match duty with
  | participant.runs.Duty.Key task1 _ committee =>
    let (r, link2) ← key.generate_on link1 task1 committee
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (participant.runs.Done.Key val), link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          participant.runs.Done (core.convert.FromSame End) residual
      ok (r1, link2)
  | participant.runs.Duty.Batch task1 _ key_share1 =>
    let (r, link2) ← batch.prepare_on link1 task1 key_share1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | batch.Prepared.Ready ready =>
        ok (core.result.Result.Ok (participant.runs.Done.Batch ready), link2)
      | batch.Prepared.Helped last =>
        ok (core.result.Result.Ok (participant.runs.Done.Helped last), link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          participant.runs.Done (core.convert.FromSame End) residual
      ok (r1, link2)
  | participant.runs.Duty.Reshare task1 _ key_share1 new =>
    let (r, link2) ← resharing.reshare_old link1 task1 key_share1 new
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (participant.runs.Done.Reshared val), link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          participant.runs.Done (core.convert.FromSame End) residual
      ok (r1, link2)
  | participant.runs.Duty.Join task1 _ joining =>
    let (r, link2) ← resharing.join_on link1 task1 joining
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (participant.runs.Done.Key val), link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          participant.runs.Done (core.convert.FromSame End) residual
      ok (r1, link2)
  | participant.runs.Duty.Signing _ signing1 =>
    let (r, link2) ← signing.sign_on link1 signing1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (participant.runs.Done.Signing val), link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          participant.runs.Done (core.convert.FromSame End) residual
      ok (r1, link2)

end moulin_majority_full
