-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::run::paired]:
    Source: 'aggregate/flat-verify/src/run.rs' -/
def _root_.aggregate_flat_verify_registered.run.paired
  {A : Type} {B : Type} (a : core.result.Result A Refusal)
  (b : core.result.Result B Refusal) :
  Result (core.result.Result (A × B) Refusal)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch a
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch b
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (A × B) (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (A × B) (core.convert.FromSame Refusal) residual

/-- Trait implementation: [aggregate_flat_verify_registered::run::{impl aggregate_flat_verify_registered::run::Runner for aggregate_flat_verify_registered::run::Checked<'_0, R>}]
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.run.Checked.Insts.Aggregate_flat_verify_registeredRunRunner {R : Type}
  (RunnerInst : run.Runner R) : run.Runner (run.Checked R) := {
}

end aggregate_flat_verify_registered
