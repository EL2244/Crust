-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.CoreSrcArrayEquality
import Rust.FlatVerify203.Funs.Lib
import Rust.FlatVerify203.Funs.Opening
import Rust.FlatVerify203.Funs.OraclePlainKeyed
import Rust.FlatVerify203.Funs.Registered
import Rust.FlatVerify203.Funs.TranscriptWhole
import Rust.FlatVerify203.Funs.Tree
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::registered::{aggregate_flat_verify_203::registered::Opened}::check]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_203.registered.Opened.check
  (self : registered.Opened) : Result (core.result.Result Unit Refusal) := do
  let start ← oracle.plain.keyed.list_start self.name
  let s := alloc.vec.Vec.deref self.distinct
  let s1 := alloc.vec.Vec.deref self.rows
  let s2 := alloc.vec.Vec.deref self.siblings
  let top ←
    tree.root start registered.TREE registered.DEPTH s s1 registered.LEAF_WORDS
      s2
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Array.Insts.CoreCmpPartialEqArray 6#usize core.cmp.PartialEqU64) top
      (some self.root)
  need b check.Check.KeyRoot

/-- [aggregate_flat_verify_203::registered::{aggregate_flat_verify_203::registered::Opened}::leaves]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.registered.Opened.leaves_loop.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec registered.Leaf) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    registered.Leaf)) (alloc.vec.Vec registered.Leaf))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some i =>
    let s := alloc.vec.Vec.deref v2
    let s1 := alloc.vec.Vec.deref v1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← opening.place s1 i1
    let i3 ← registered.LEAF_WORDS * i2
    let l ← registered.Leaf.at s i3
    let leaves1 ← alloc.vec.Vec.push leaves l
    ok (cont (iter1, leaves1))

/-- [aggregate_flat_verify_203::registered::{aggregate_flat_verify_203::registered::Opened}::leaves]: loop 0:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.registered.Opened.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U64)
  (leaves : alloc.vec.Vec registered.Leaf) :
  Result (alloc.vec.Vec registered.Leaf)
  := do
  loop
    (fun (iter1, leaves1) => registered.Opened.leaves_loop.body v v1 v2 iter1
      leaves1)
    (iter, leaves)

/-- [aggregate_flat_verify_203::registered::{aggregate_flat_verify_203::registered::Opened}::leaves]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_203.registered.Opened.leaves
  (self : registered.Opened) : Result (alloc.vec.Vec registered.Leaf) := do
  let i := alloc.vec.Vec.len self.queries
  let leaves := alloc.vec.Vec.with_capacity registered.Leaf i
  let i1 := alloc.vec.Vec.len self.queries
  registered.Opened.leaves_loop { start := 0#usize, «end» := i1 } self.queries
    self.distinct self.rows leaves

/-- [aggregate_flat_verify_203::registered::open]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_203.registered.open
  (tr : transcript.whole.Reader)
  (p : ((Array Std.U64 8#usize) × (Array Std.U64 6#usize)))
  (positions : Slice Std.U32) :
  Result ((core.result.Result registered.Opened Refusal) ×
    transcript.whole.Reader)
  := do
  let («name», root) := p
  let distinct ← opening.distinct positions
  let i := alloc.vec.Vec.len distinct
  let i1 ← i * registered.LEAF_WORDS
  let (r, tr1) ← transcript.whole.Reader.hints tr i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let rows ← alloc.slice.Slice.to_vec core.clone.CloneU64 val
    let s := alloc.vec.Vec.deref distinct
    let i2 ← tree.siblings registered.DEPTH s
    let i3 ← i2 * transcript.whole.DIGEST
    let (r1, tr2) ← transcript.whole.Reader.hints tr1 i3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let siblings ← alloc.slice.Slice.to_vec core.clone.CloneU64 val1
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 positions
      ok (core.result.Result.Ok
        { «name», root, queries := v, distinct, rows, siblings }, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          registered.Opened (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        registered.Opened (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

end aggregate_flat_verify_203
