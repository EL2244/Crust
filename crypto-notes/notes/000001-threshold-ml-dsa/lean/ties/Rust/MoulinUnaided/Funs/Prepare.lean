-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Committee
import Rust.MoulinUnaided.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::prepare::expanded]:
    Source: 'moulin/unaided/src/prepare.rs' -/
def _root_.moulin_unaided.prepare.expanded
  (crs : moulin_mpc.crs.Crs) (channel : moulin_mpc.channel.Channel)
  (layout : moulin_mpc.layout.Layout) :
  Result Bool
  := do
  if channel.is_party
  then
    let s := alloc.vec.Vec.deref channel.parties.signers
    moulin_mpc.crs.Crs.holds crs channel.crs_seed s layout
  else ok true

/-- [moulin_unaided::prepare::quorum]:
    Source: 'moulin/unaided/src/prepare.rs' -/
def _root_.moulin_unaided.prepare.quorum
  (committee1 : committee.Committee) (key : share.GroupKey)
  (signers : Slice Std.U8) :
  Result Bool
  := do
  let b ← committee.Committee.is_quorum committee1 signers
  if b
  then
    let a ← committee.Committee.hash committee1
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 key.committee a
  else ok false

/-- [moulin_unaided::prepare::{impl moulin_unaided::prepare::Prepare for moulin_mpc::crs::Crs}::prepare_reshare]:
    Source: 'moulin/unaided/src/prepare.rs' -/
def _root_.moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_reshare
  (self : moulin_mpc.crs.Crs) (committee1 : committee.Committee)
  (key : share.GroupKey) (signers : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    moulin_mpc.crs.Crs)
  := do
  let b ← prepare.quorum committee1 key signers
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let p ← placement.Placement.reshare
    let l ← placement.Placement.impl.layout p
    let self1 ←
      moulin_mpc.crs.Crs.expand_for self (some key.crs_seed) signers l
    ok (core.result.Result.Ok (), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_unaided::prepare::{impl moulin_unaided::prepare::Prepare for moulin_mpc::crs::Crs}::prepare_batch]:
    Source: 'moulin/unaided/src/prepare.rs' -/
def _root_.moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_batch
  (self : moulin_mpc.crs.Crs) (committee1 : committee.Committee)
  (key : share.GroupKey) (signers : Slice Std.U8) (attempts : Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    moulin_mpc.crs.Crs)
  := do
  let b ← prepare.quorum committee1 key signers
  let b1 : Bool ←
    if b
    then
      do
      let i ← lift (UScalar.cast .Usize attempts)
      moulin_mpc.task.batch_size i
    else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← lift (UScalar.cast .Usize attempts)
    let p ← placement.Placement.batch i
    let l ← placement.Placement.impl.layout p
    let self1 ←
      moulin_mpc.crs.Crs.expand_for self (some key.crs_seed) signers l
    ok (core.result.Result.Ok (), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_unaided::prepare::{impl moulin_unaided::prepare::Prepare for moulin_mpc::crs::Crs}::prepare_keygen]:
    Source: 'moulin/unaided/src/prepare.rs' -/
def _root_.moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_keygen
  (self : moulin_mpc.crs.Crs) (committee1 : committee.Committee) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    moulin_mpc.crs.Crs)
  := do
  let i ← committee.Committee.threshold committee1
  let r ← committee.Committee.key_params committee1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← committee.Committee.indices committee1
    let s := alloc.vec.Vec.deref v
    let p ← placement.Placement.keygen val.key
    let l ← placement.Placement.impl.layout p
    let self1 ← moulin_mpc.crs.Crs.expand_for self none s l
    ok (core.result.Result.Ok (), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- Trait implementation: [moulin_unaided::prepare::{impl moulin_unaided::prepare::Prepare for moulin_mpc::crs::Crs}]
    Source: 'moulin/unaided/src/prepare.rs' -/
@[reducible]
def _root_.moulin_unaided.moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare : prepare.Prepare
  moulin_mpc.crs.Crs := {
  prepare_keygen :=
    moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_keygen
  prepare_batch :=
    moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_batch
  prepare_reshare :=
    moulin_mpc.crs.Crs.Insts.Moulin_unaidedPreparePrepare.prepare_reshare
}

end moulin_unaided
