-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Dist
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::circuit::hot::SETS]
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.circuit.hot.SETS : Result Std.Usize := do
  let i ← dist.TOP_BITS
  1#usize <<< i

/-- [moulin_majority_full::circuit::hot::take_bit]: loop body 0:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.hot.take_bit_loop.body
  (bit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some set =>
    let i ← lift (set &&& bit)
    if i = 0#usize
    then
      let f ← Slice.index_usize values set
      let i1 ← lift (set ||| bit)
      let f1 ← Slice.index_usize values i1
      let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let s ← Slice.update values set f2
      ok (cont (iter1, s))
    else ok (cont (iter1, values))

/-- [moulin_majority_full::circuit::hot::take_bit]: loop 0:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.hot.take_bit_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice field.Fp)
  (bit : Std.Usize) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, values1) => circuit.hot.take_bit_loop.body bit iter1 values1)
    (iter, values)

/-- [moulin_majority_full::circuit::hot::take_bit]:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
def _root_.moulin_majority_full.circuit.hot.take_bit
  (values : Slice field.Fp) (bit : Std.Usize) : Result (Slice field.Fp) := do
  let i ← circuit.hot.SETS
  circuit.hot.take_bit_loop { start := 0#usize, «end» := i } values bit

/-- [moulin_majority_full::circuit::hot::on_sets]: loop body 0:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.hot.on_sets_loop.body
  (iter : core.ops.range.Range Std.Usize) (values : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← 1#usize <<< i
    let values1 ← circuit.hot.take_bit values i1
    ok (cont (iter1, values1))

/-- [moulin_majority_full::circuit::hot::on_sets]: loop 0:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.hot.on_sets_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, values1) => circuit.hot.on_sets_loop.body iter1 values1)
    (iter, values)

/-- [moulin_majority_full::circuit::hot::on_sets]:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
def _root_.moulin_majority_full.circuit.hot.on_sets
  (values : Slice field.Fp) : Result (Slice field.Fp) := do
  let i ← dist.TOP_BITS
  circuit.hot.on_sets_loop { start := 0#usize, «end» := i } values

/-- [moulin_majority_full::circuit::hot::one_hot]: loop body 0:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.hot.one_hot_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some run =>
    let i ← circuit.hot.SETS
    let i1 ← i * run
    let i2 ← run + 1#usize
    let i3 ← circuit.hot.SETS
    let i4 ← i3 * i2
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) x
        { start := i1, «end» := i4 }
    let s1 ← circuit.hot.on_sets s
    let x1 := index_mut_back s1
    ok (cont (iter1, x1))

/-- [moulin_majority_full::circuit::hot::one_hot]: loop 0:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.hot.one_hot_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => circuit.hot.one_hot_loop.body iter1 x1)
    (iter, x)

/-- [moulin_majority_full::circuit::hot::one_hot]:
    Source: 'moulin/majority-full/src/circuit/hot.rs' -/
def _root_.moulin_majority_full.circuit.hot.one_hot (x : Slice field.Fp) : Result (Slice field.Fp) := do
  let i := Slice.len x
  let i1 ← circuit.hot.SETS
  let i2 ← i / i1
  circuit.hot.one_hot_loop { start := 0#usize, «end» := i2 } x

end moulin_majority_full
