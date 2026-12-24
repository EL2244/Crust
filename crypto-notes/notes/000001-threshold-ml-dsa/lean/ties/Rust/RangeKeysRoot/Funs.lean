-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeysRoot.Types
import Rust.RangeKeysRoot.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : range_keys.Ext]

/-- [range_keys::root::{range_keys::root::Approver}::new]:
    Source: 'range-keys/src/root.rs' -/
def _root_.range_keys.root.Approver.new
  (domain : Array Std.U8 32#usize) (list : Slice Std.U8)
  (policy : nilas_root.Policy) :
  Result (core.result.Result root.Approver Abort)
  := do
  let r ← shape.Group.new domain list
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok { group := val, policy })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      root.Approver (core.convert.FromSame Abort) residual

/-- [range_keys::root::{range_keys::root::Approver}::passed]:
    Source: 'range-keys/src/root.rs' -/
def _root_.range_keys.root.Approver.passed
  (self : root.Approver) (card1 : Slice Std.U8) (now : Std.U64) :
  Result (core.result.Result nilas.certificate.Certified Abort)
  := do
  let r ← card.check self.group card1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← nilas_root.Policy.allows self.policy val.terms now
    if b
    then
      ok (core.result.Result.Ok
        {
          list := self.group.list.hash,
          signers := (alloc.vec.Vec.new Std.U8),
          pk := val.pk,
          terms := val.terms
        })
    else ok (core.result.Result.Err Abort.Terms)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      nilas.certificate.Certified (core.convert.FromSame Abort) residual

/-- [range_keys::root::{range_keys::root::Approver}::plain]:
    Source: 'range-keys/src/root.rs' -/
def _root_.range_keys.root.Approver.plain
  (self : root.Approver) (card1 : Slice Std.U8) (now : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← root.Approver.passed self card1 now
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← nilas_root.plain.string val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [range_keys::root::{range_keys::root::Approver}::x509]:
    Source: 'range-keys/src/root.rs' -/
def _root_.range_keys.root.Approver.x509
  (self : root.Approver) (root1 : nilas_root.x509.Anchor)
  (card1 : Slice Std.U8) (now : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← root.Approver.passed self card1 now
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← nilas_root.x509.range_keys_string root1 val
    match r1 with
    | core.result.Result.Ok string => ok (core.result.Result.Ok string)
    | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Terms)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

end range_keys
