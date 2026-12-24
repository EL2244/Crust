-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLargeRun.Types
import Rust.FrazilLargeRun.Funs.Batch
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::batch::{frazil_large::batch::Batch}::start]:
    Source: 'frazil-large/src/lib.rs' -/
def _root_.frazil_large.batch.Batch.start
  (t : (key.Share × large_engine.keys.Keys × (large_engine.base.Planes
  large_engine.base.Small Std.U32))) (salt : large_engine.keys.Salt)
  (request : large_engine.keys.Request) (p : (items.Order × items.Seat))
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (share, keys, ring) := t
  let (order, seat) := p
  let r ← batch.layout seat.profile order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let given := alloc.vec.Vec.with_capacity large_engine.base.Data 3#usize
    let (wires, plan) := val
    let o ← large_engine.keys.Keys.among keys seat.profile.terms
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some keys1 =>
      let (b, given1) ←
        if order.kits
        then ok (true, given)
        else
          do
          let p1 ←
            large_engine.base.Planes.Insts.CoreCloneClone.clone
              large_engine.base.Small.Insts.CoreCloneClone
              large_engine.base.Small.Insts.Large_engineBaseBaseU32
              core.clone.CloneU32 ring
          let given2 ←
            alloc.vec.Vec.push given (large_engine.base.Data.Small p1)
          ok (false, given2)
      let b1 ← items.Order.loads { order with kits := b }
      let given2 ←
        if b1
        then
          do
          let p1 ←
            large_engine.base.Planes.Insts.CoreCloneClone.clone
              large_engine.base.Q.Insts.CoreCloneClone
              large_engine.base.Q.Insts.Large_engineBaseBaseU32
              core.clone.CloneU32 share.vectors.turns
          let given3 ← alloc.vec.Vec.push given1 (large_engine.base.Data.Q p1)
          let i ← large_engine.keys.Keys.impl.me keys1
          let p2 ← batch.selectors seat.profile i
          alloc.vec.Vec.push given3 (large_engine.base.Data.Q p2)
        else ok given1
      let r1 ←
        large_engine.run.Run.start keys1 plan request salt (given2,
          alloc.vec.Vec.new large_engine.base.Data) fresh
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (run, out) := val1
        ok (core.result.Result.Ok
          ({ run, keys := keys1, seat, wires, order := { order with kits := b }
           }, out))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

end frazil_large
