-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.RegisteredColumns
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::columns::plain::column]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/columns/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.columns.plain.column_loop.body
  (keys1 : Slice keys.Key) (nibbles : Slice (Array Std.U32 256#usize))
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some z =>
    let i ← z >>> registered.LOG_PLACES
    let i1 ← 1#usize <<< registered.LOG_PLACES
    let i2 ← z % i1
    let i3 ← registered.columns.coefficient keys1 nibbles c i i2
    let values1 ← alloc.vec.Vec.push values i3
    ok (cont (iter1, values1))

/-- [aggregate_flat_verify_registered::registered::columns::plain::column]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/columns/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.columns.plain.column_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.Key)
  (nibbles : Slice (Array Std.U32 256#usize)) (c : Std.Usize)
  (values : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, values1) => registered.columns.plain.column_loop.body keys1
      nibbles c iter1 values1)
    (iter, values)

/-- [aggregate_flat_verify_registered::registered::columns::plain::column]:
    Source: 'aggregate/flat-verify/src/registered/columns/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.plain.column
  (keys1 : Slice keys.Key) (nibbles : Slice (Array Std.U32 256#usize))
  (n : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← n + registered.LOG_PLACES
  let i1 ← 1#usize <<< i
  let values := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 ← n + registered.LOG_PLACES
  let i3 ← 1#usize <<< i2
  registered.columns.plain.column_loop { start := 0#usize, «end» := i3 } keys1
    nibbles c values

/-- [aggregate_flat_verify_registered::registered::columns::plain::{aggregate_flat_verify_registered::registered::columns::plain::Columns}::new]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.columns.plain.Columns.new_loop.body
  (keys1 : Slice keys.Key) (n : Std.Usize)
  (nibbles : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let s := alloc.vec.Vec.deref nibbles
    let v ← registered.columns.plain.column keys1 s n c
    let all1 ← alloc.vec.Vec.push all v
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::registered::columns::plain::{aggregate_flat_verify_registered::registered::columns::plain::Columns}::new]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.columns.plain.Columns.new_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.Key)
  (n : Std.Usize) (nibbles : alloc.vec.Vec (Array Std.U32 256#usize))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, all1) => registered.columns.plain.Columns.new_loop.body keys1
      n nibbles iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::registered::columns::plain::{aggregate_flat_verify_registered::registered::columns::plain::Columns}::new]:
    Source: 'aggregate/flat-verify/src/registered/columns/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.plain.Columns.new
  {T0 : Type} (runRunnerInst : run.Runner T0) (keys1 : Slice keys.Key)
  (n : Std.Usize) (run1 : T0) :
  Result registered.columns.plain.Columns
  := do
  let nibbles ← registered.columns.nibble_rows runRunnerInst keys1 n run1
  let i ← registered.COLUMNS
  let all ←
    registered.columns.plain.Columns.new_loop { start := 0#usize, «end» := i }
      keys1 n nibbles (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  ok { values := all }

/-- [aggregate_flat_verify_registered::registered::columns::plain::{aggregate_flat_verify_registered::registered::columns::plain::Columns}::column]:
    Source: 'aggregate/flat-verify/src/registered/columns/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.plain.Columns.column
  (self : registered.columns.plain.Columns) (c : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U64)) self.values c
  ok (alloc.vec.Vec.deref v)

end aggregate_flat_verify_registered
