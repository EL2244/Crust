-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::weights::power_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/weights.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.weights.power_sum_loop.body
  (y : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize) (product : fp.Fp)
  (square : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some b =>
    let f ← Slice.index_usize y b
    let f1 ← fp.Fp.ONE
    let f2 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f
    let f3 ← Slice.index_usize y b
    let f4 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f3 square
    let f5 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f2 f4
    let product1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul product f5
    let square1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul square square
    ok (cont (iter1, product1, square1))

/-- [aggregate_flat_verify_registered::weights::power_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/weights.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.weights.power_sum_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice fp.Fp) (product : fp.Fp)
  (square : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, product1, square1) => weights.power_sum_loop.body y iter1
      product1 square1)
    (iter, product, square)

/-- [aggregate_flat_verify_registered::weights::power_sum]:
    Source: 'aggregate/flat-verify/src/weights.rs' -/
def _root_.aggregate_flat_verify_registered.weights.power_sum (y : Slice fp.Fp) (base : fp.Fp) : Result fp.Fp := do
  let product ← fp.Fp.ONE
  let i := Slice.len y
  weights.power_sum_loop { start := 0#usize, «end» := i } y product base

end aggregate_flat_verify_registered
