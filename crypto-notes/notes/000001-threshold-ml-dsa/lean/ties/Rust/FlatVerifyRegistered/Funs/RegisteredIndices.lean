-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::indices::eq_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/indices.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.indices.eq_at_loop.body
  (point : Slice fp.Fp) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (product : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some k =>
    let i ← j >>> k
    let i1 ← lift (i &&& 1#usize)
    let f ←
      if i1 = 1#usize
      then Slice.index_usize point k
      else
        do
        let f1 ← Slice.index_usize point k
        let f2 ← fp.Fp.ONE
        fp.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f1
    let product1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul product f
    ok (cont (iter1, product1))

/-- [aggregate_flat_verify_registered::registered::indices::eq_at]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/indices.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.indices.eq_at_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice fp.Fp) (j : Std.Usize)
  (product : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, product1) => registered.indices.eq_at_loop.body point j iter1
      product1)
    (iter, product)

/-- [aggregate_flat_verify_registered::registered::indices::eq_at]:
    Source: 'aggregate/flat-verify/src/registered/indices.rs' -/
def _root_.aggregate_flat_verify_registered.registered.indices.eq_at
  (point : Slice fp.Fp) (j : Std.Usize) : Result fp.Fp := do
  let i := Slice.len point
  let i1 ← j >>> i
  if i1 != 0#usize
  then ok fp.Fp.ZERO
  else
    let product ← fp.Fp.ONE
    let i2 := Slice.len point
    registered.indices.eq_at_loop { start := 0#usize, «end» := i2 } point j
      product

/-- [aggregate_flat_verify_registered::registered::indices::below]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/indices.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.indices.below_loop.body
  (point : Slice fq.F) (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let x ← Slice.index_usize point k
    let i ← s >>> k
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let f ← fq.F.ONE
      let f1 ← fq.F.Insts.CoreOpsArithSubFF.sub f x
      let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul x sum
      let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add f1 f2
      ok (cont (iter1, sum1))
    else
      let f ← fq.F.Insts.CoreOpsArithMulFF.mul x sum
      let sum1 ← fq.F.Insts.CoreOpsArithSubFF.sub sum f
      ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::indices::below]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/indices.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.indices.below_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice fq.F) (s : Std.Usize)
  (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => registered.indices.below_loop.body point s iter1
      sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::indices::below]:
    Source: 'aggregate/flat-verify/src/registered/indices.rs' -/
def _root_.aggregate_flat_verify_registered.registered.indices.below
  (point : Slice fq.F) (s : Std.Usize) : Result fq.F := do
  let i := Slice.len point
  let i1 ← s >>> i
  if i1 != 0#usize
  then fq.F.ONE
  else
    let i2 := Slice.len point
    registered.indices.below_loop { start := 0#usize, «end» := i2 } point s
      fq.F.ZERO

end aggregate_flat_verify_registered
