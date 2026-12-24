-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Keys
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::statement::held::plain::seen]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.plain.seen_loop.body
  (addresses : Slice Std.U64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let i1 ← Slice.index_usize addresses i
    let i2 ← Slice.index_usize addresses j
    ok (cont (iter1, found || (i1 = i2)))

/-- [aggregate_flat_verify_203::statement::held::plain::seen]: loop 0:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.plain.seen_loop
  (iter : core.ops.range.Range Std.Usize) (addresses : Slice Std.U64)
  (j : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => statement.held.plain.seen_loop.body addresses j
      iter1 found1)
    (iter, found)

/-- [aggregate_flat_verify_203::statement::held::plain::seen]:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.statement.held.plain.seen
  (addresses : Slice Std.U64) (j : Std.Usize) : Result Bool := do
  statement.held.plain.seen_loop { start := 0#usize, «end» := j } addresses j
    false

/-- [aggregate_flat_verify_203::statement::held::plain::apart]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.plain.apart_loop.body
  (addresses : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let s := alloc.vec.Vec.deref addresses
    let b ← statement.held.plain.seen s j
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_flat_verify_203::statement::held::plain::apart]: loop 0:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.plain.apart_loop
  (iter : core.ops.range.Range Std.Usize) (addresses : alloc.vec.Vec Std.U64) :
  Result Bool
  := do
  loop
    (fun iter1 => statement.held.plain.apart_loop.body addresses iter1)
    iter

/-- [aggregate_flat_verify_203::statement::held::plain::apart]:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.plain.apart
  (addresses : alloc.vec.Vec Std.U64) : Result Bool := do
  let i := alloc.vec.Vec.len addresses
  statement.held.plain.apart_loop { start := 0#usize, «end» := i } addresses

/-- [aggregate_flat_verify_203::statement::held::plain::challenge]:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.plain.challenge
  (mu : Array Std.U8 64#usize) (w1 : Array Std.U8 768#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let x ← mldsa.keccak.Xof.shake256
  let s ← lift (Array.to_slice mu)
  let x1 ← mldsa.keccak.Xof.with x s
  let s1 ← lift (Array.to_slice w1)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let stream ← mldsa.keccak.Xof.finish x2
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze stream s2
  ok (to_slice_mut_back s3)

/-- [aggregate_flat_verify_203::statement::held::plain::challenges]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.plain.challenges_loop.body
  (mu : Slice (Array Std.U8 64#usize)) (w1 : Slice (Array Std.U8 768#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let a ← Slice.index_usize mu j
    let a1 ← Slice.index_usize w1 j
    let a2 ← statement.held.plain.challenge a a1
    let all1 ← alloc.vec.Vec.push all a2
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::statement::held::plain::challenges]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.plain.challenges_loop
  (iter : core.ops.range.Range Std.Usize) (mu : Slice (Array Std.U8 64#usize))
  (w1 : Slice (Array Std.U8 768#usize))
  (all : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, all1) => statement.held.plain.challenges_loop.body mu w1 iter1
      all1)
    (iter, all)

/-- [aggregate_flat_verify_203::statement::held::plain::challenges]:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.plain.challenges
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0)
  (mu : Slice (Array Std.U8 64#usize)) (w1 : Slice (Array Std.U8 768#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  let i := Slice.len w1
  statement.held.plain.challenges_loop { start := 0#usize, «end» := i } mu w1
    (alloc.vec.Vec.new (Array Std.U8 48#usize))

/-- [aggregate_flat_verify_203::statement::held::plain::representative]:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.plain.representative
  {T0 : Type} (TextsInst : statement.held.Texts T0) (held1 : keys.Held)
  (index : Std.Usize) (messages : T0) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← keys.Held.impl.keys held1
  let k ← Slice.index_usize s index
  let s1 ← TextsInst.of messages index
  mldsa.hash.mu_internal k.tr s1

/-- [aggregate_flat_verify_203::statement::held::plain::representatives]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.plain.representatives_loop.body
  {T1 : Type} (TextsInst : statement.held.Texts T1) (held1 : keys.Held)
  (indices : Slice Std.Usize) (messages : T1)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let i ← Slice.index_usize indices j
    let a ← statement.held.plain.representative TextsInst held1 i messages
    let all1 ← alloc.vec.Vec.push all a
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::statement::held::plain::representatives]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.plain.representatives_loop
  {T1 : Type} (TextsInst : statement.held.Texts T1)
  (iter : core.ops.range.Range Std.Usize) (held1 : keys.Held)
  (indices : Slice Std.Usize) (messages : T1)
  (all : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, all1) => statement.held.plain.representatives_loop.body
      TextsInst held1 indices messages iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::statement::held::plain::representatives]:
    Source: 'aggregate/flat-verify/src/statement/held/plain.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.plain.representatives
  {T0 : Type} {T1 : Type} (runRunnerInst : run.Runner T0) (TextsInst :
  statement.held.Texts T1) (run1 : T0) (held1 : keys.Held)
  (indices : Slice Std.Usize) (messages : T1) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len indices
  statement.held.plain.representatives_loop TextsInst
    { start := 0#usize, «end» := i } held1 indices messages (alloc.vec.Vec.new
    (Array Std.U8 64#usize))

end aggregate_flat_verify_203
