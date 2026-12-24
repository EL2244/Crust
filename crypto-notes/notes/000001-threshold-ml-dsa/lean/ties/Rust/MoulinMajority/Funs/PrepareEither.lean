-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.PackedMod
import Rust.MoulinMajority.Funs.PackedStep
import Rust.MoulinMajority.Funs.Plain
import Rust.MoulinMajority.Funs.Prepare
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::prepare::{impl moulin_majority::prepare::Program for moulin_majority::prepare::Either}::outputs]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram.outputs
  (self : prepare.Either) : Result prepare.Outputs := do
  match self with
  | prepare.Either.Plain plain1 => plain.Plain.impl.outputs plain1
  | prepare.Either.Packed packed1 => packed.Packed.impl.outputs packed1

/-- [moulin_majority::prepare::{impl moulin_majority::prepare::Program for moulin_majority::prepare::Either}::step]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram.step
  (self : prepare.Either) (e : prepare.Early) (landed : wire.Landed) :
  Result ((core.result.Result (Option ((alloc.vec.Vec wire.Field) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))) Abort)
    × prepare.Either)
  := do
  match self with
  | prepare.Either.Plain plain1 =>
    let (r, plain2) ← plain.Plain.step plain1 e landed
    ok (r, prepare.Either.Plain plain2)
  | prepare.Either.Packed packed1 =>
    let (r, packed2) ← packed.Packed.step packed1 e landed
    ok (r, prepare.Either.Packed packed2)

/-- [moulin_majority::prepare::{impl moulin_majority::prepare::Program for moulin_majority::prepare::Either}::new]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram.new
  (task : committee.Task) : Result prepare.Either := do
  if task.group.k = 0#usize
  then let p ← plain.Plain.new task
       ok (prepare.Either.Plain p)
  else let p ← packed.Packed.new task
       ok (prepare.Either.Packed p)

/-- Trait implementation: [moulin_majority::prepare::{impl moulin_majority::prepare::Program for moulin_majority::prepare::Either}]
    Source: 'moulin/majority/src/prepare.rs' -/
@[reducible]
def _root_.moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram : prepare.Program
  prepare.Either := {
  new := prepare.Either.Insts.Moulin_majorityPrepareProgram.new
  step := prepare.Either.Insts.Moulin_majorityPrepareProgram.step
  outputs := prepare.Either.Insts.Moulin_majorityPrepareProgram.outputs
}

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<moulin_majority::prepare::Either>}::start]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.PrepareEither.start
  (share : committee.Share) (task : Slice Std.U8)
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((prepare.Prepare prepare.Either) × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let b ← committee.Committee.is_own share.public.committee
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← committee.Task.read_batch task share.public
    match o with
    | none => ok (core.result.Result.Err Abort.Task)
    | some task1 =>
      prepare.Prepare.start_on
        prepare.Either.Insts.Moulin_majorityPrepareProgram share task1 seed
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((prepare.Prepare prepare.Either) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

end moulin_majority
