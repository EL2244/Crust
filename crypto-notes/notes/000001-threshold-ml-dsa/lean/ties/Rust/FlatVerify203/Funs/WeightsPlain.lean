-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Fp
import Rust.FlatVerify203.Funs.Fq
import Rust.FlatVerify203.Funs.Matrix
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Funs.Weights
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::weights::plain::six_bytes]: loop body 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.weights.plain.six_bytes_loop.body
  (ct : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← «at» + i
    let i2 := Slice.len ct
    if i1 < i2
    then
      let i3 ← «at» + i
      let i4 ← Slice.index_usize ct i3
      let i5 ← lift (UScalar.cast .U64 i4)
      let i6 ← 8#usize * i
      let i7 ← i5 <<< i6
      let word1 ← lift (word ||| i7)
      ok (cont (iter1, word1))
    else ok (cont (iter1, word))

/-- [aggregate_flat_verify_203::weights::plain::six_bytes]: loop 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.weights.plain.six_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (ct : Slice Std.U8)
  («at» : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => weights.plain.six_bytes_loop.body ct «at» iter1
      word1)
    (iter, word)

/-- [aggregate_flat_verify_203::weights::plain::six_bytes]:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.weights.plain.six_bytes
  (ct : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  weights.plain.six_bytes_loop { start := 0#usize, «end» := 6#usize } ct «at»
    0#u64

/-- [aggregate_flat_verify_203::weights::plain::field]:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
def _root_.aggregate_flat_verify_203.weights.plain.field
  (ct : Slice Std.U8) («at» : Std.Usize) (bits : Std.Usize) :
  Result Std.U64
  := do
  let i ← «at» / 8#usize
  let i1 ← weights.plain.six_bytes ct i
  let i2 ← «at» % 8#usize
  let i3 ← i1 >>> i2
  let i4 ← 1#u64 <<< bits
  let i5 ← i4 - 1#u64
  let value ← lift (i3 &&& i5)
  let i6 ← lift (UScalar.cast .Usize fp.BITS)
  let i7 ← i6 - bits
  let i8 ← value <<< i7
  let i9 ← fp.P
  i8 % i9

/-- [aggregate_flat_verify_203::weights::plain::fields_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.weights.plain.fields_at_loop.body
  (ct : Slice Std.U8) (kept : Array Std.Usize 2#usize) (i : Std.Usize)
  (rho : fp.Fp) (iter : core.ops.range.Range Std.Usize) (sum : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ← matrix.DEGREE * i
    let i2 ← i1 + matrix.DEGREE
    let i3 ← i2 - 1#usize
    let i4 ← i3 - j
    let i5 ← Array.index_usize kept 0#usize
    let i6 ← Array.index_usize kept 1#usize
    let i7 ← i5 + i6
    let «at» ← i4 * i7
    let i8 ← Array.index_usize kept 0#usize
    let first ← weights.plain.field ct «at» i8
    let i9 ← Array.index_usize kept 0#usize
    let i10 ← «at» + i9
    let i11 ← Array.index_usize kept 1#usize
    let second ← weights.plain.field ct i10 i11
    let f ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul sum rho
    let f1 ← fp.Fp.base first
    let f2 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let f3 ← fp.Fp.base second
    let f4 ← fp.Fp.times_x f3
    let sum1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f2 f4
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::weights::plain::fields_at]: loop 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.weights.plain.fields_at_loop
  (iter : core.ops.range.Range Std.Usize) (ct : Slice Std.U8)
  (kept : Array Std.Usize 2#usize) (i : Std.Usize) (rho : fp.Fp) (sum : fp.Fp)
  :
  Result fp.Fp
  := do
  loop
    (fun (iter1, sum1) => weights.plain.fields_at_loop.body ct kept i rho iter1
      sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::weights::plain::fields_at]:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.weights.plain.fields_at
  (ct : Slice Std.U8) (kept : Array Std.Usize 2#usize) (i : Std.Usize)
  (rho : fp.Fp) :
  Result fp.Fp
  := do
  weights.plain.fields_at_loop { start := 0#usize, «end» := matrix.DEGREE } ct
    kept i rho fp.Fp.ZERO

/-- [aggregate_flat_verify_203::weights::plain::squared]: loop body 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.weights.plain.squared_loop.body
  (iter : core.ops.range.Range Std.Usize) (square : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done square)
  | some _ =>
    let square1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul square square
    ok (cont (iter1, square1))

/-- [aggregate_flat_verify_203::weights::plain::squared]: loop 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.weights.plain.squared_loop
  (iter : core.ops.range.Range Std.Usize) (square : fp.Fp) : Result fp.Fp := do
  loop
    (fun (iter1, square1) => weights.plain.squared_loop.body iter1 square1)
    (iter, square)

/-- [aggregate_flat_verify_203::weights::plain::squared]:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.weights.plain.squared (x : fp.Fp) (k : Std.Usize) : Result fp.Fp := do
  weights.plain.squared_loop { start := 0#usize, «end» := k } x

/-- [aggregate_flat_verify_203::weights::plain::shift_table]: loop body 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.weights.plain.shift_table_loop.body
  (rho : fp.Fp) (eq : alloc.vec.Vec fp.Fp) (wrap : fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec fp.Fp)
  (next : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.Fp)
    × fp.Fp) (alloc.vec.Vec fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some t =>
    let table1 ← alloc.vec.Vec.push table next
    let f ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul rho next
    let i ← matrix.DEGREE - 1#usize
    let i1 ← i - t
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Fp) eq i1
    let f2 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul wrap f1
    let next1 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f2
    ok (cont (iter1, table1, next1))

/-- [aggregate_flat_verify_203::weights::plain::shift_table]: loop 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.weights.plain.shift_table_loop
  (iter : core.ops.range.Range Std.Usize) (rho : fp.Fp)
  (eq : alloc.vec.Vec fp.Fp) (wrap : fp.Fp) (table : alloc.vec.Vec fp.Fp)
  (next : fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  loop
    (fun (iter1, table1, next1) => weights.plain.shift_table_loop.body rho eq
      wrap iter1 table1 next1)
    (iter, table, next)

/-- [aggregate_flat_verify_203::weights::plain::shift_table]:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
def _root_.aggregate_flat_verify_203.weights.plain.shift_table
  (y : Slice fp.Fp) (rho : fp.Fp) : Result (alloc.vec.Vec fp.Fp) := do
  let eq ← fp.eq_table y
  let f ← weights.plain.squared rho 12#usize
  let f1 ← fp.Fp.ONE
  let wrap ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let table := alloc.vec.Vec.with_capacity fp.Fp matrix.DEGREE
  let next ← weights.power_sum y rho
  weights.plain.shift_table_loop { start := 0#usize, «end» := matrix.DEGREE }
    rho eq wrap table next

/-- [aggregate_flat_verify_203::weights::plain::point_weight]: loop body 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.weights.plain.point_weight_loop.body
  (xu : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (product : fq.F)
  (square : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × Std.U32) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some b =>
    let f ← Slice.index_usize xu b
    let f1 ← fq.F.ONE
    let f2 ← fq.F.Insts.CoreOpsArithSubFF.sub f1 f
    let f3 ← Slice.index_usize xu b
    let f4 ← fq.F.scale f3 square
    let f5 ← fq.F.Insts.CoreOpsArithAddFF.add f2 f4
    let product1 ← fq.F.Insts.CoreOpsArithMulFF.mul product f5
    let square1 ← fq.mulq square square
    ok (cont (iter1, product1, square1))

/-- [aggregate_flat_verify_203::weights::plain::point_weight]: loop 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.weights.plain.point_weight_loop
  (iter : core.ops.range.Range Std.Usize) (xu : Slice fq.F) (product : fq.F)
  (square : Std.U32) :
  Result fq.F
  := do
  loop
    (fun (iter1, product1, square1) => weights.plain.point_weight_loop.body xu
      iter1 product1 square1)
    (iter, product, square)

/-- [aggregate_flat_verify_203::weights::plain::point_weight]:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
def _root_.aggregate_flat_verify_203.weights.plain.point_weight
  (xu : Slice fq.F) (zeta : Std.U32) : Result fq.F := do
  let product ← fq.F.ONE
  let i := Slice.len xu
  weights.plain.point_weight_loop { start := 0#usize, «end» := i } xu product
    zeta

/-- [aggregate_flat_verify_203::weights::plain::transform_table]: loop body 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.weights.plain.transform_table_loop.body
  (xu : Slice fq.F) (eq : alloc.vec.Vec fq.F)
  (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) eq i
    let i1 ← mldsa.ntt_point i
    let f1 ← weights.plain.point_weight xu i1
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let table1 ← alloc.vec.Vec.push table f2
    ok (cont (iter1, table1))

/-- [aggregate_flat_verify_203::weights::plain::transform_table]: loop 0:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.weights.plain.transform_table_loop
  (iter : core.ops.range.Range Std.Usize) (xu : Slice fq.F)
  (eq : alloc.vec.Vec fq.F) (table : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, table1) => weights.plain.transform_table_loop.body xu eq iter1
      table1)
    (iter, table)

/-- [aggregate_flat_verify_203::weights::plain::transform_table]:
    Source: 'aggregate/flat-verify/src/weights/plain.rs' -/
def _root_.aggregate_flat_verify_203.weights.plain.transform_table
  (rho : Slice fq.F) (xu : Slice fq.F) : Result (alloc.vec.Vec fq.F) := do
  let eq ← fq.eq_table rho
  let table := alloc.vec.Vec.with_capacity fq.F mldsa.N
  weights.plain.transform_table_loop { start := 0#usize, «end» := mldsa.N } xu
    eq table

end aggregate_flat_verify_203
