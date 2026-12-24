-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.FormsTwoLayer
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.Messages
import Rust.AggregateVerify.Funs.PinsFields
import Rust.AggregateVerify.Funs.SystemsPinned
import Rust.AggregateVerify.Funs.TableAccumulator
import Rust.AggregateVerify.Funs.TableOwn
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.Pins
import Rust.AggregateVerify.Types.SystemsSystem
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::messages::test_with]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.test_with
  (spare : Std.Usize) (key : Slice Std.U64) (ln : Std.U8) :
  Result (Option Unit)
  := do
  let bytes1 ← messages.tie_bytes
  let o ← messages.fixed_pool bytes1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let fixed ← messages.fixed_places
    let s ← lift (Array.to_slice val)
    let v ← Array.index_usize fixed 0#usize
    let s1 := alloc.vec.Vec.deref v
    let v1 ← Array.index_usize fixed 1#usize
    let s2 := alloc.vec.Vec.deref v1
    let o1 ← messages.hashed s s1 s2
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 ← lift (Array.to_slice val)
      let v2 ← messages.tie_point
      let s4 := alloc.vec.Vec.deref v2
      let o2 ← messages.table_plain spare s3 fixed 8#usize s4
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i ←
          core.cmp.Ord.min.trait_default core.cmp.OrdU8 ln header.LARGE_LN
        let ln1 ← lift (core.convert.num.FromUsizeU8.from i)
        let point ←
          systems.pinned.table_point 4#usize key 49#usize messages.TIE_TAG
        let s5 := alloc.vec.Vec.deref point
        let o3 ← messages.meets_full spare bytes1 ln1 s5
        let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          if val3
          then
            let s6 ← lift (Array.to_slice val)
            let s7 := alloc.vec.Vec.deref point
            let o4 ← messages.meets_fixed spare s6 fixed ln1 s7
            let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              if val1
              then
                let o5 ← messages.known_value spare
                let cf5 ←
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch o5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let b ← field.E.Insts.CoreCmpPartialEqE.eq val2 val5
                  let val6 ← if b
                             then ok val4
                             else ok false
                  core.bool.Bool.then_some val6 ()
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    Unit residual
              else core.bool.Bool.then_some false ()
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                Unit residual
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            Unit residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Unit residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Unit residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Unit residual

/-- [aggregate_verify::forms::two_layer::test]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.test
  (p : pins.SystemPin) (sys : systems.system.System 4#usize) :
  Result (Option Unit)
  := do
  let s := alloc.vec.Vec.deref sys.params
  let i ← pins.fields.Pin.ln p.pin
  let b ← forms.two_layer.above s i
  let r ← base.check b base.Check.UnusedCode
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o1 ← core.option.Option.as_ref sys.own
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global val
      let s1 ← pins.fields.Pin.key p.pin
      let o3 ← table.own.Own.test o2 s1 sys.terms
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let o4 ← core.option.Option.as_ref sys.accumulator
        let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global val1
          let s2 ← pins.fields.Pin.key p.pin
          let o5 ← table.accumulator.Accumulator.test a sys.terms s2
          let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i1 ← pins.fields.Pin.version p.pin
            let o6 ← header.Version.from_byte i1
            let cf5 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o6
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let i2 ← header.Version.spare val2
              let s3 ← pins.fields.Pin.key p.pin
              let i3 ← pins.fields.Pin.ln p.pin
              messages.test_with i2 s3 i3
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                Unit residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              Unit residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            Unit residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Unit residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Unit residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Unit residual

end aggregate_verify
