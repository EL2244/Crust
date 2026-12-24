-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainAnnounced.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_fields

variable [X : chain_fields.Ext]

/-- [chain_prepared::layout::{chain_prepared::layout::Announced}::lists]:
    Source: 'prepared/src/layout.rs' -/
def _root_.chain_fields.layout.Announced.lists
  (self : layout.Announced) (n : Std.Usize) (bytes1 : Slice Std.U8) :
  Result (Option chain_relay.layout.Lists)
  := do
  let o ← parts.before n bytes1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (some { self with before := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      chain_relay.layout.Lists residual

/-- [chain_prepared::layout::{impl chain_relay::layout::Layout for chain_prepared::layout::Announced}::frame]:
    Source: 'prepared/src/layout.rs' -/
def _root_.chain_fields.layout.Announced.Insts.Chain_relayLayoutLayout.frame
  (self : layout.Announced) (n : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← layout.Announced.lists self n body
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    chain_relay.layout.Lists.Insts.Chain_relayLayoutLayout.frame val n body
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [chain_prepared::layout::{impl chain_relay::layout::Layout for chain_prepared::layout::Announced}::part]:
    Source: 'prepared/src/layout.rs' -/
def _root_.chain_fields.layout.Announced.Insts.Chain_relayLayoutLayout.part
  (self : layout.Announced) (signature : Slice Std.U8) :
  Result (Option (Slice Std.U8))
  := do
  chain_relay.layout.Lists.Insts.Chain_relayLayoutLayout.part self signature

end chain_fields
