-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.AllocSrcAlloc
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OuterParams
import Rust.AggregateVerify.Funs.OuterSteps
import Rust.AggregateVerify.Funs.Statement
import Rust.AggregateVerify.Funs.TableAccumulator
import Rust.AggregateVerify.Funs.TableOwn
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterParams
import Rust.AggregateVerify.Types.OuterSteps
import Rust.AggregateVerify.Types.Statement
import Rust.AggregateVerify.Types.SystemsSystem
import Rust.AggregateVerify.Types.TableAccumulator
import Rust.AggregateVerify.Types.TableOwn
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::params_of]: loop body 0:
    Source: 'aggregate/verify/src/systems/system.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.system.System4.params_of_loop.body
  (kind_words : Slice (alloc.vec.Vec Std.U64)) (stack : layout.Stack)
  (iter : core.ops.range.Range Std.Usize)
  (kinds : alloc.vec.Vec outer.params.Params) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    outer.params.Params)) (core.result.Result (alloc.vec.Vec
    outer.params.Params) base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok kinds))
  | some i =>
    let v ← Slice.index_usize kind_words i
    let s := alloc.vec.Vec.deref v
    let r ← outer.params.Params.from_words s stack
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let kinds1 ← alloc.vec.Vec.push kinds val
      ok (cont (iter1, kinds1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec outer.params.Params) (core.convert.FromSame
          base.Error) residual
      ok (done r1)

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::params_of]: loop 0:
    Source: 'aggregate/verify/src/systems/system.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.system.System4.params_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (kind_words : Slice (alloc.vec.Vec Std.U64)) (stack : layout.Stack)
  (kinds : alloc.vec.Vec outer.params.Params) :
  Result (core.result.Result (alloc.vec.Vec outer.params.Params) base.Error)
  := do
  loop
    (fun (iter1, kinds1) => systems.system.System4.params_of_loop.body
      kind_words stack iter1 kinds1)
    (iter, kinds)

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::params_of]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.params_of
  (kind_words : Slice (alloc.vec.Vec Std.U64)) (stack : layout.Stack) :
  Result (core.result.Result (alloc.vec.Vec outer.params.Params) base.Error)
  := do
  let i := Slice.len kind_words
  systems.system.System4.params_of_loop { start := 0#usize, «end» := i }
    kind_words stack (alloc.vec.Vec.new outer.params.Params)

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::own_of]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.own_of
  («with» : Option (systems.system.System 4#usize)) :
  Result (Option (alloc.sync.Arc table.own.Own))
  := do
  match «with» with
  | none => ok none
  | some s =>
    match s.own with
    | none => ok none
    | some own =>
      let a ←
        alloc.sync.Arc.Insts.CoreCloneClone.clone
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone own
      ok (some a)

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::with_params]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.with_params
  (kind_words : Slice (alloc.vec.Vec Std.U64))
  (terms : table.terms.Terms 4#usize)
  («with» : Option (systems.system.System 4#usize)) (regroup : Bool) :
  Result (core.result.Result (systems.system.System 4#usize) base.Error)
  := do
  let i ← lift (UScalar.cast .Usize terms.mu_max)
  let i1 ← lift (UScalar.cast .Usize terms.m_max)
  let i2 ← lift (UScalar.cast .Usize terms.lty)
  let r ←
    systems.system.System4.params_of kind_words
      { mu_max := i, m_max := i1, lty := i2 }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← systems.system.System4.own_of «with»
    match o with
    | none =>
      if regroup
      then
        let r1 ← table.own.Own.side_by_side terms
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let own ← alloc.sync.Arc.new val1
          ok (core.result.Result.Ok
            {
              params := val,
              own := (some own),
              stack := { mu_max := i, m_max := i1, lty := i2 },
              terms,
              accumulator := none
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (systems.system.System 4#usize) (core.convert.FromSame base.Error)
            residual
      else
        let r1 ← table.own.Own.new terms
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let own ← alloc.sync.Arc.new val1
          ok (core.result.Result.Ok
            {
              params := val,
              own := (some own),
              stack := { mu_max := i, m_max := i1, lty := i2 },
              terms,
              accumulator := none
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (systems.system.System 4#usize) (core.convert.FromSame base.Error)
            residual
    | some _ =>
      ok (core.result.Result.Ok
        {
          params := val,
          own := o,
          stack := { mu_max := i, m_max := i1, lty := i2 },
          terms,
          accumulator := none
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (systems.system.System 4#usize) (core.convert.FromSame base.Error)
      residual

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::accumulator_of]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.accumulator_of
  («with» : Option (systems.system.System 4#usize)) :
  Result (Option (alloc.sync.Arc table.accumulator.Accumulator))
  := do
  match «with» with
  | none => ok none
  | some s =>
    match s.accumulator with
    | none => ok none
    | some accumulator =>
      let a ←
        alloc.sync.Arc.Insts.CoreCloneClone.clone
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone accumulator
      ok (some a)

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::with_accumulator]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.with_accumulator
  (kind_words : Slice (alloc.vec.Vec Std.U64))
  (terms : table.terms.Terms 4#usize)
  («with» : Option (systems.system.System 4#usize)) (ln : Std.U8) :
  Result (core.result.Result (systems.system.System 4#usize) base.Error)
  := do
  let r ← systems.system.System4.with_params kind_words terms «with» true
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← systems.system.System4.accumulator_of «with»
    match o with
    | none =>
      let i ← table.accumulator.columns ln
      let r1 ← table.accumulator.Accumulator.at val.terms val.stack i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let accumulator ← alloc.sync.Arc.new val1
        ok (core.result.Result.Ok
          { val with accumulator := (some accumulator) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (systems.system.System 4#usize) (core.convert.FromSame base.Error)
          residual
    | some _ => ok (core.result.Result.Ok { val with accumulator := o })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (systems.system.System 4#usize) (core.convert.FromSame base.Error)
      residual

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::check_acc]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.check_acc
  {T0 : Type} (coreopsfunctionFnOnceT0TupleShared0SliceE4OptionE4Inst :
  core.ops.function.FnOnce T0 (Slice (field.E 4#usize)) (Option (field.E
  4#usize))) (self : systems.system.System 4#usize)
  (st : statement.Statement 4#usize) (held : T0) :
  Result (core.result.Result Unit base.Error)
  := do
  match self.accumulator with
  | none => ok (core.result.Result.Err base.Error.Encoding)
  | some accumulator =>
    match st.acc with
    | none => ok (core.result.Result.Err base.Error.Encoding)
    | some p =>
      let (point, value) := p
      let a ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global accumulator
      let s := alloc.vec.Vec.deref point
      let r ← table.accumulator.Accumulator.value a s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref point
        let o ←
          coreopsfunctionFnOnceT0TupleShared0SliceE4OptionE4Inst.call_once held
            s1
        let r1 ← core.option.Option.ok_or o base.Error.Encoding
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let found ← field.E.Insts.CoreOpsArithAddEE.add val val1
          let b ← field.E.Insts.CoreCmpPartialEqE.eq found value
          base.check b base.Check.Accumulator
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame base.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::systems::system::parsed]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.parsed
  (D : Std.Usize) (stmt : Slice Std.U64) (acc_vars : Std.Usize)
  (payload : Std.Usize) (sl : Std.Usize) :
  Result (core.result.Result (statement.Statement D) base.Error)
  := do
  let i ← shake.hw D
  let o ← core.bool.Bool.then_some (acc_vars > 0#usize) acc_vars
  let r ← statement.parse_statement D stmt i o sl
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue s =>
    let i1 := Slice.len s.payload
    let r1 ← base.check (i1 = payload) base.Check.StatementLength
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (statement.Statement D) (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (statement.Statement D) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::check_own]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.check_own
  (self : systems.system.System 4#usize) (kind : Std.Usize)
  (claimed : outer.steps.Claimed) (proof : Slice Std.U64) :
  Result (core.result.Result (statement.Statement 4#usize) base.Error)
  := do
  let s := alloc.vec.Vec.deref self.params
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
      outer.params.Params) s kind
  let r ← core.option.Option.ok_or o base.Error.Encoding
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      systems.system.parsed 4#usize claimed.stmt val.acc_vars val.payload
        val.lay.sl
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue s1 =>
      let o1 ← core.option.Option.as_ref self.own
      let r2 ← core.option.Option.ok_or o1 base.Error.Encoding
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let o2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global val1
        let r3 ← outer.steps.check_outer val self.stack claimed proof o2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok s1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (statement.Statement 4#usize) (core.convert.FromSame base.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (statement.Statement 4#usize) (core.convert.FromSame base.Error)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (statement.Statement 4#usize) (core.convert.FromSame base.Error)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (statement.Statement 4#usize) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::systems::system::{aggregate_verify::systems::system::System<4usize>}::check_with_accumulator]:
    Source: 'aggregate/verify/src/systems/system.rs' -/
def _root_.aggregate_verify.systems.system.System4.check_with_accumulator
  {T0 : Type} (coreopsfunctionFnOnceT0TupleShared0SliceE4OptionE4Inst :
  core.ops.function.FnOnce T0 (Slice (field.E 4#usize)) (Option (field.E
  4#usize))) (self : systems.system.System 4#usize) (kind : Std.Usize)
  (claimed : outer.steps.Claimed) (proof : Slice Std.U64) (held : T0) :
  Result (core.result.Result Unit base.Error)
  := do
  let r ← systems.system.System4.check_own self kind claimed proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue s =>
    systems.system.System4.check_acc
      coreopsfunctionFnOnceT0TupleShared0SliceE4OptionE4Inst self s held
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame base.Error) residual

end aggregate_verify
