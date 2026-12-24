-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.Statement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::statement::element]:
    Source: 'aggregate/verify/src/statement.rs' -/
def _root_.aggregate_verify.statement.element
  (D : Std.Usize) (stmt : Slice Std.U64) (start : Std.Usize) (i : Std.Usize) :
  Result (field.E D)
  := do
  let per ← 16#usize / D
  let i1 ← i / per
  let i2 ← 16#usize * i1
  let i3 ← start + i2
  let i4 ← i % per
  let i5 ← D * i4
  let «at» ← i3 + i5
  let i6 ← «at» + D
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) stmt { start := «at», «end» := i6 }
  field.E.join D s

/-- [aggregate_verify::statement::zeros::{impl core::ops::function::FnMut<(&'_ u64,), bool> for aggregate_verify::statement::zeros::{closure}}::call_mut]:
    Source: 'aggregate/verify/src/statement.rs' -/
def _root_.aggregate_verify.statement.zeros.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : statement.zeros.closure) (tupled_args : Std.U64) :
  Result (Bool × statement.zeros.closure)
  := do
  ok (decide (tupled_args = 0#u64), c)

/-- [aggregate_verify::statement::zeros::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for aggregate_verify::statement::zeros::{closure}}::call_once]:
    Source: 'aggregate/verify/src/statement.rs' -/
def _root_.aggregate_verify.statement.zeros.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : statement.zeros.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    statement.zeros.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
      c i
  ok b

/-- Trait implementation: [aggregate_verify::statement::zeros::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for aggregate_verify::statement::zeros::{closure}}]
    Source: 'aggregate/verify/src/statement.rs' -/
@[reducible]
def _root_.aggregate_verify.statement.zeros.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce statement.zeros.closure Std.U64 Bool := {
  call_once :=
    statement.zeros.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [aggregate_verify::statement::zeros::{impl core::ops::function::FnMut<(&'_ u64,), bool> for aggregate_verify::statement::zeros::{closure}}]
    Source: 'aggregate/verify/src/statement.rs' -/
@[reducible]
def _root_.aggregate_verify.statement.zeros.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut statement.zeros.closure Std.U64 Bool := {
  FnOnceInst :=
    statement.zeros.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    statement.zeros.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [aggregate_verify::statement::zeros]:
    Source: 'aggregate/verify/src/statement.rs' -/
def _root_.aggregate_verify.statement.zeros (w : Slice Std.U64) : Result Bool := do
  let i ← core.slice.Slice.iter w
  let (b, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
      statement.zeros.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool i ()
  ok b

/-- [aggregate_verify::statement::parse_statement]: loop body 0:
    Source: 'aggregate/verify/src/statement.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.statement.parse_statement_loop0.body
  (D : Std.Usize) (stmt : Slice Std.U64) (per : Std.Usize) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (padded : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done padded)
  | some b =>
    let i ← 16#usize * b
    let i1 ← start + i
    let i2 ← D * per
    let i3 ← i1 + i2
    let i4 ← b + 1#usize
    let i5 ← 16#usize * i4
    let i6 ← start + i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) stmt { start := i3, «end» := i6 }
    let b1 ← statement.zeros s
    ok (cont (iter1, padded && b1))

/-- [aggregate_verify::statement::parse_statement]: loop 0:
    Source: 'aggregate/verify/src/statement.rs' -/
@[rust_loop]
def _root_.aggregate_verify.statement.parse_statement_loop0
  (D : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stmt : Slice Std.U64) (per : Std.Usize) (start : Std.Usize) (padded : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, padded1) => statement.parse_statement_loop0.body D stmt per
      start iter1 padded1)
    (iter, padded)

/-- [aggregate_verify::statement::parse_statement]: loop body 1:
    Source: 'aggregate/verify/src/statement.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.statement.parse_statement_loop1.body
  {D : Std.Usize} (stmt : Slice Std.U64) (n : Std.Usize) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (point : alloc.vec.Vec (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E D))) (alloc.vec.Vec (field.E D)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some k =>
    let i ← n - 1#usize
    let i1 ← i - k
    let e ← statement.element D stmt start i1
    let point1 ← alloc.vec.Vec.push point e
    ok (cont (iter1, point1))

/-- [aggregate_verify::statement::parse_statement]: loop 1:
    Source: 'aggregate/verify/src/statement.rs' -/
@[rust_loop]
def _root_.aggregate_verify.statement.parse_statement_loop1
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (stmt : Slice Std.U64) (n : Std.Usize) (start : Std.Usize)
  (point : alloc.vec.Vec (field.E D)) :
  Result (alloc.vec.Vec (field.E D))
  := do
  loop
    (fun (iter1, point1) => statement.parse_statement_loop1.body stmt n start
      iter1 point1)
    (iter, point)

/-- [aggregate_verify::statement::parse_statement]:
    Source: 'aggregate/verify/src/statement.rs' -/
def _root_.aggregate_verify.statement.parse_statement
  (D : Std.Usize) (stmt : Slice Std.U64) (hw : Std.Usize)
  (acc_coords : Option Std.Usize) (sl : Std.Usize) :
  Result (core.result.Result (statement.Statement D) base.Error)
  := do
  if sl > 30#usize
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let i := Slice.len stmt
    let i1 ← 1#usize <<< sl
    if i > i1
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      let i2 := Slice.len stmt
      let i3 ← 3#usize * hw
      let i4 ← 2#usize + i3
      if i2 < i4
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        let i5 ← Slice.index_usize stmt 0#usize
        let r ← base.check (i5 = 1#u64) base.Check.Statement
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i6 ← 3#usize * hw
          let «at» ← 2#usize + i6
          match acc_coords with
          | none =>
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) stmt
                { start := «at» }
            ok (core.result.Result.Ok { acc := none, payload := s })
          | some n =>
            let i7 := Slice.len stmt
            if n > i7
            then ok (core.result.Result.Err base.Error.Encoding)
            else
              let per ← 16#usize / D
              let total ← n + 1#usize
              let i8 ← core.num.Usize.div_ceil «at» 16#usize
              let start ← i8 * 16#usize
              let blocks ← core.num.Usize.div_ceil total per
              let i9 ← blocks - 1#usize
              let i10 ← per * i9
              let in_last ← total - i10
              let i11 ← blocks - 1#usize
              let i12 ← 16#usize * i11
              let i13 ← start + i12
              let i14 ← D * in_last
              let «end» ← i13 + i14
              let i15 := Slice.len stmt
              if «end» > i15
              then ok (core.result.Result.Err base.Error.Encoding)
              else
                let s ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) stmt
                    { start := «at», «end» := start }
                let padded ← statement.zeros s
                let i16 ← blocks - 1#usize
                let padded1 ←
                  statement.parse_statement_loop0 D
                    { start := 0#usize, «end» := i16 } stmt per start padded
                let r1 ← base.check padded1 base.Check.AccumulatorPadding
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let point := alloc.vec.Vec.with_capacity (field.E D) n
                  let point1 ←
                    statement.parse_statement_loop1
                      { start := 0#usize, «end» := n } stmt n start point
                  let e ← statement.element D stmt start n
                  let s1 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)
                      stmt { start := «end» }
                  ok (core.result.Result.Ok
                    { acc := (some (point1, e)), payload := s1 })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (statement.Statement D) (core.convert.FromSame base.Error)
                    residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (statement.Statement D) (core.convert.FromSame base.Error) residual

end aggregate_verify
