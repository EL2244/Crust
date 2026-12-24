-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiRefusal
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.Pins
import Rust.AggregateVerify.Types.Systems
import Rust.AggregateVerify.Types.SystemsSystem
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::forms::one_message::names]:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
def _root_.aggregate_verify.forms.one_message.names
  (p : pins.SystemPin) (c : header.Header) («class» : Std.U8) :
  Result Bool
  := do
  let b ← systems.serves c p.pin
  if b
  then ok (p.class = «class»)
  else ok false

/-- [aggregate_verify::forms::one_message::first_named]: loop body 0:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.forms.one_message.first_named_loop.body
  (pins1 : Slice pins.SystemPin) (c : header.Header) («class» : Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let sp ← Slice.index_usize pins1 i
    let b ← forms.one_message.names sp c «class»
    if b
    then ok (done o)
    else ok (cont iter1)

/-- [aggregate_verify::forms::one_message::first_named]: loop 0:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
@[rust_loop]
def _root_.aggregate_verify.forms.one_message.first_named_loop
  (iter : core.ops.range.Range Std.Usize) (pins1 : Slice pins.SystemPin)
  (c : header.Header) («class» : Std.U8) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => forms.one_message.first_named_loop.body pins1 c «class»
      iter1)
    iter

/-- [aggregate_verify::forms::one_message::first_named]:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
def _root_.aggregate_verify.forms.one_message.first_named
  (pins1 : Slice pins.SystemPin) (c : header.Header) («class» : Std.U8) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len pins1
  forms.one_message.first_named_loop { start := 0#usize, «end» := i } pins1 c
    «class»

/-- [aggregate_verify::forms::one_message::named]:
    Source: 'aggregate/verify/src/forms/one_message.rs' -/
def _root_.aggregate_verify.forms.one_message.named
  {T0 : Type} (systemsSourceInst : systems.Source T0) (s : T0)
  (c : header.Header) («class» : Std.U8) :
  Result (core.result.Result (pins.SystemPin × ((systems.system.System 4#usize)
    × (alloc.vec.Vec (Option Std.Usize)))) api.refusal.Refusal)
  := do
  let pins1 ← systemsSourceInst.pins s
  let o ← forms.one_message.first_named pins1 c «class»
  let r ←
    core.option.Option.ok_or o (api.refusal.Refusal.Proof (base.Error.Check
      base.Check.SystemByte))
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← systemsSourceInst.ready s val
    let r1 ← core.option.Option.ok_or o1 api.refusal.Refusal.Unsupported
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let sp ← Slice.index_usize pins1 val
      ok (core.result.Result.Ok (sp, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (pins.SystemPin × ((systems.system.System 4#usize) × (alloc.vec.Vec
        (Option Std.Usize)))) (core.convert.FromSame api.refusal.Refusal)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (pins.SystemPin × ((systems.system.System 4#usize) × (alloc.vec.Vec
      (Option Std.Usize)))) (core.convert.FromSame api.refusal.Refusal)
      residual

end aggregate_verify
