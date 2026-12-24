-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Keys
import Rust.FlatVerifyRegistered.Funs.OraclePlain
import Rust.FlatVerifyRegistered.Funs.OraclePlainKeyed
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.RegisteredColumnsPlain
import Rust.FlatVerifyRegistered.Funs.RegisteredEncodePlain
import Rust.FlatVerifyRegistered.Funs.RegisteredHeader
import Rust.FlatVerifyRegistered.Funs.Run
import Rust.FlatVerifyRegistered.Funs.Tree
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::derive::KEPT]
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.derive.KEPT : Std.Usize := registered.LOG_PLACES

/-- [aggregate_flat_verify_registered::registered::derive::addresses]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.derive.addresses_loop.body
  (keys1 : Slice keys.Key) (iter : core.ops.range.Range Std.Usize)
  (addresses : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done addresses)
  | some i =>
    let k ← Slice.index_usize keys1 i
    let i1 ← keys.Key.address k
    let addresses1 ← alloc.vec.Vec.push addresses i1
    ok (cont (iter1, addresses1))

/-- [aggregate_flat_verify_registered::registered::derive::addresses]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.derive.addresses_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.Key)
  (addresses : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, addresses1) => registered.derive.addresses_loop.body keys1
      iter1 addresses1)
    (iter, addresses)

/-- [aggregate_flat_verify_registered::registered::derive::addresses]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.addresses
  (keys1 : Slice keys.Key) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len keys1
  registered.derive.addresses_loop { start := 0#usize, «end» := i } keys1
    (alloc.vec.Vec.new Std.U64)

/-- [aggregate_flat_verify_registered::registered::derive::listed]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.derive.listed_loop.body
  (keys1 : Slice keys.Key) (iter : core.ops.range.Range Std.Usize)
  (listed : alloc.vec.Vec registered.derive.Listed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    registered.derive.Listed)) (alloc.vec.Vec registered.derive.Listed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done listed)
  | some i =>
    let k ← Slice.index_usize keys1 i
    let k1 ← Slice.index_usize keys1 i
    let b ← keys.Key.has_short_matrix k1
    let listed1 ←
      alloc.vec.Vec.push listed ({ tr := k.tr, absent := b } :
        registered.derive.Listed)
    ok (cont (iter1, listed1))

/-- [aggregate_flat_verify_registered::registered::derive::listed]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.derive.listed_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.Key)
  (listed : alloc.vec.Vec registered.derive.Listed) :
  Result (alloc.vec.Vec registered.derive.Listed)
  := do
  loop
    (fun (iter1, listed1) => registered.derive.listed_loop.body keys1 iter1
      listed1)
    (iter, listed)

/-- [aggregate_flat_verify_registered::registered::derive::listed]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.listed
  (keys1 : Slice keys.Key) :
  Result (alloc.vec.Vec registered.derive.Listed)
  := do
  let i := Slice.len keys1
  registered.derive.listed_loop { start := 0#usize, «end» := i } keys1
    (alloc.vec.Vec.new registered.derive.Listed)

/-- [aggregate_flat_verify_registered::registered::derive::levels]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.derive.levels_loop.body
  (start : oracle.plain.keyed.Start) (iter : core.ops.range.Range Std.Usize)
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 4#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U64 4#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done levels)
  | some height =>
    let i ← height - registered.derive.KEPT
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U64 4#usize))) levels i1
    let s := alloc.vec.Vec.deref v
    let level ← tree.parents_of start registered.TREE height 0#usize s
    let levels1 ← alloc.vec.Vec.push levels level
    ok (cont (iter1, levels1))

/-- [aggregate_flat_verify_registered::registered::derive::levels]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.derive.levels_loop
  (iter : core.ops.range.Range Std.Usize) (start : oracle.plain.keyed.Start)
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 4#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, levels1) => registered.derive.levels_loop.body start iter1
      levels1)
    (iter, levels)

/-- [aggregate_flat_verify_registered::registered::derive::levels]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.levels
  (start : oracle.plain.keyed.Start)
  (kept : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let levels ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U64
      4#usize))) kept
  let i ← registered.derive.KEPT + 1#usize
  let i1 ← registered.DEPTH + 1#usize
  registered.derive.levels_loop { start := i, «end» := i1 } start levels

/-- [aggregate_flat_verify_registered::registered::derive::{aggregate_flat_verify_registered::registered::derive::KeyTable}::build]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.KeyTable.build
  {T0 : Type} (runRunnerInst : run.Runner T0) (keys1 : Slice keys.Key)
  (n : Std.Usize) (run1 : T0) :
  Result registered.derive.KeyTable
  := do
  let columns ←
    registered.columns.plain.Columns.new
      (run.Checked.Insts.Aggregate_flat_verify_registeredRunRunner
      runRunnerInst) keys1 n run1
  let v ← keys.hashes keys1
  let s := alloc.vec.Vec.deref v
  let «name» ← oracle.plain.list_name s
  let start ← oracle.plain.keyed.list_start «name»
  let v1 ←
    registered.encode.plain.block_level
      (run.Checked.Insts.Aggregate_flat_verify_registeredRunRunner
      runRunnerInst) start columns run1
  let levels ← registered.derive.levels start v1
  let v2 ← registered.derive.addresses keys1
  let s1 := alloc.vec.Vec.deref v2
  let i ← registered.DEPTH - registered.derive.KEPT
  let v3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.U64 4#usize))) levels i
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      4#usize)) v3 0#usize
  let header ← registered.header.Header.new s1 n «name» a
  let indices ← registered.derive.listed keys1
  let id ← registered.header.Header.id header
  ok { indices, columns, header, id }

/-- [aggregate_flat_verify_registered::registered::derive::{aggregate_flat_verify_registered::registered::derive::KeyTable}::derive]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.KeyTable.derive
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (list : Slice (Array Std.U8 1952#usize)) (run1 : T0) :
  Result (core.result.Result registered.derive.KeyTable Refused)
  := do
  let i := Slice.len list
  let o ← registered.log_indices i
  match o with
  | none => ok (core.result.Result.Err Refused.Unsupported)
  | some n =>
    let b ← ext.tables_hold
    if b
    then
      let r ← keys.plain.expand runRunnerInst list run1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let kt ← registered.derive.KeyTable.build runRunnerInst s n run1
        ok (core.result.Result.Ok kt)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          registered.derive.KeyTable (core.convert.FromSame Refused) residual
    else ok (core.result.Result.Err Refused.Unsupported)

/-- [aggregate_flat_verify_registered::registered::derive::{aggregate_flat_verify_registered::registered::derive::KeyTable}::derive_bytes]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.KeyTable.derive_bytes
  {T0 : Type} {T1 : Type} (coreconvertAsRefT0SliceU8Inst : core.convert.AsRef
  T0 (Slice Std.U8)) (runRunnerInst : run.Runner T1) (list : Slice T0)
  (run1 : T1) :
  Result (core.result.Result registered.derive.KeyTable Refused)
  := do
  let o ← keys.wrong_length coreconvertAsRefT0SliceU8Inst list
  match o with
  | none =>
    let i := Slice.len list
    let o1 ← registered.log_indices i
    let b := core.option.Option.is_none o1
    if b
    then ok (core.result.Result.Err Refused.Unsupported)
    else
      let v ← keys.copied coreconvertAsRefT0SliceU8Inst list
      let s := alloc.vec.Vec.deref v
      registered.derive.KeyTable.derive runRunnerInst s run1
  | some index => ok (core.result.Result.Err (Refused.KeyLength index))

/-- [aggregate_flat_verify_registered::registered::derive::{aggregate_flat_verify_registered::registered::derive::KeyTable}::indices]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.KeyTable.impl.indices
  (self : registered.derive.KeyTable) :
  Result (Slice registered.derive.Listed)
  := do
  ok (alloc.vec.Vec.deref self.indices)

/-- [aggregate_flat_verify_registered::registered::derive::{aggregate_flat_verify_registered::registered::derive::KeyTable}::columns]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.KeyTable.impl.columns
  (self : registered.derive.KeyTable) :
  Result registered.columns.plain.Columns
  := do
  ok self.columns

/-- [aggregate_flat_verify_registered::registered::derive::{aggregate_flat_verify_registered::registered::derive::KeyTable}::header]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.KeyTable.impl.header
  (self : registered.derive.KeyTable) : Result registered.header.Header := do
  ok self.header

/-- [aggregate_flat_verify_registered::registered::derive::{aggregate_flat_verify_registered::registered::derive::KeyTable}::id]:
    Source: 'aggregate/flat-verify/src/registered/derive.rs' -/
def _root_.aggregate_flat_verify_registered.registered.derive.KeyTable.impl.id
  (self : registered.derive.KeyTable) : Result (Array Std.U8 64#usize) := do
  ok self.id

end aggregate_flat_verify_registered
