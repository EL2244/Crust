-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.PackedFinish
import Rust.MoulinMajority.Funs.PackedMod
import Rust.MoulinMajority.Funs.Suite
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::packed::{moulin_majority::packed::Packed}::step]:
    Source: 'moulin/majority/src/packed/mod.rs' -/
def _root_.moulin_majority.packed.Packed.step
  (self : packed.Packed) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result (Option ((alloc.vec.Vec wire.Field) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))) Abort)
    × packed.Packed)
  := do
  match e.ch.round.val with
  | 2 =>
    let (p, self1) ← packed.Packed.deal self e.ch
    ok (core.result.Result.Ok (some p), self1)
  | 3 =>
    let (p, self1) ← packed.Packed.third self e landed
    ok (core.result.Result.Ok (some p), self1)
  | 4 =>
    let (p, self1) ← packed.Packed.fourth self e landed
    ok (core.result.Result.Ok (some p), self1)
  | 12 =>
    let (r, self1) ← packed.finish.Packed.keep self e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | 13 =>
    let (r, self1) ← packed.finish.Packed.join self e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | 14 =>
    let i ← 4#usize * suite.D
    let i1 ← 2#usize * suite.D
    let (p, self1) ← packed.finish.Packed.next_coin self e landed i i1
    ok (core.result.Result.Ok (some p), self1)
  | 15 =>
    let (r, self1) ← packed.finish.Packed.fold self e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | 16 =>
    let i ← Array.index_usize self.l.pieces 0#usize
    let i1 ← 2#usize * i
    let i2 ← i1 + 4#usize
    let i3 ← suite.D * i2
    let i4 ← 3#usize * suite.D
    let (p, self1) ← packed.finish.Packed.next_coin self e landed i3 i4
    ok (core.result.Result.Ok (some p), self1)
  | 17 =>
    let (r, self1) ← packed.finish.Packed.last self e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | _ =>
    if 5#usize <= e.ch.round
    then
      if e.ch.round <= 11#usize
      then
        let (p, self1) ← packed.Packed.program self e landed
        ok (core.result.Result.Ok (some p), self1)
      else
        let r ← packed.finish.Packed.test self e.ch landed
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok none, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
              (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
              (core.convert.FromSame Abort) residual
          ok (r1, self)
    else
      let r ← packed.finish.Packed.test self e.ch landed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok none, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
            (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
            (core.convert.FromSame Abort) residual
        ok (r1, self)

end moulin_majority
