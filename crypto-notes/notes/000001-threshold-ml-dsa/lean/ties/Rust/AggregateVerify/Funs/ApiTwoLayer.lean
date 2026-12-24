-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Check
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.KeyList
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.Systems
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Models.Plain
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.ApiNeed
import Rust.AggregateVerify.Types.ApiOpenError
import Rust.AggregateVerify.Types.ApiPublicKey
import Rust.AggregateVerify.Types.ApiRefusal
import Rust.AggregateVerify.Types.FormsTwoLayer
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.KeyList
import Rust.AggregateVerify.Types.PairList
import Rust.AggregateVerify.Types.RegisterFast
import Rust.AggregateVerify.Types.Signers
import Rust.AggregateVerify.Types.Systems
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::api::two_layer::register]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.register
  {T0 : Type} (registerfastRunnerInst : register.fast.Runner T0)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (salt : key_list.Salt) (runner : T0)
  :
  Result (core.result.Result key_list.KeyList key_list.ListError)
  := do
  key_list.register_with registerfastRunnerInst header.Version.Module
    header.Version.Module list salt runner

/-- [aggregate_verify::api::two_layer::rebuild]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.rebuild
  {T0 : Type} (registerfastRunnerInst : register.fast.Runner T0)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (c : header.Header) (runner : T0) :
  Result (core.result.Result key_list.KeyList key_list.ListError)
  := do
  key_list.rebuild_with registerfastRunnerInst header.Version.Module list c
    runner

/-- [aggregate_verify::api::two_layer::open]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.open
  (bytes1 : Slice Std.U8) (trusted : header.Id) :
  Result (core.result.Result header.Header api.open_error.OpenError)
  := do
  header.Header.open header.Version.Module bytes1 trusted

/-- [aggregate_verify::api::two_layer::check_signature]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.check_signature
  (r : key_list.KeyList) (m : api.message.Message) (index : Std.U32)
  (sig : Slice Std.U8) :
  Result (core.result.Result key_list.Checked api.public_key.BadSignature)
  := do
  let h ← key_list.KeyList.header r
  let v ← header.Header.impl.version h
  let b ←
    header.Version.Insts.CoreCmpPartialEqVersion.eq v header.Version.Module
  let r1 ← base.demand b api.public_key.BadSignature.Index
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    key_list.KeyList.check_signature r m index sig
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key_list.Checked (core.convert.FromSame api.public_key.BadSignature)
      residual

/-- [aggregate_verify::api::two_layer::load_for]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.load_for (c : header.Header) : Result systems.Systems := do
  systems.load_for header.Version.Module c

/-- [aggregate_verify::api::two_layer::load]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.load (wanted : Slice Std.U8) : Result systems.Systems := do
  systems.load header.Version.Module wanted

/-- [aggregate_verify::api::two_layer::verify]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.verify
  (s : systems.Systems) (c : header.Header) (m : api.message.Message)
  (b : Slice Std.U8) (need : api.need.Need) :
  Result (core.result.Result signers.Signers api.refusal.Refusal)
  := do
  let r ←
    forms.two_layer.verify_as
      systems.Systems.Insts.Aggregate_verifySystemsSource header.Version.Module
      s c (forms.two_layer.Asked.One m need) b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o, _) ← alloc.vec.Vec.pop Global val
    core.option.Option.ok_or o api.refusal.Refusal.Unsupported
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signers.Signers (core.convert.FromSame api.refusal.Refusal) residual

/-- [aggregate_verify::api::two_layer::verify_each]:
    Source: 'aggregate/verify/src/api/two_layer.rs' -/
def _root_.aggregate_verify.api.two_layer.verify_each
  (s : systems.Systems) (c : header.Header)
  (pair_lists : Slice pair_list.PairList) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec signers.Signers)
    api.refusal.Refusal)
  := do
  forms.two_layer.verify_as systems.Systems.Insts.Aggregate_verifySystemsSource
    header.Version.Module s c (forms.two_layer.Asked.PairLists pair_lists) b

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::max_len]:
    Source: 'aggregate/verify/src/header.rs' -/
def _root_.aggregate_verify.header.Header.max_len (self : header.Header) : Result Std.Usize := do
  systems.max_len self

end aggregate_verify
