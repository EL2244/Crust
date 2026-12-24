-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
import Rust.GraupelFhe.Funs.Generator
import Rust.GraupelFhe.Funs.Kernel
import Rust.GraupelFhe.Funs.Opening
import Rust.GraupelFhe.Funs.Plaintext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::weights::axis_entry]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.axis_entry_loop.body
  (x : Slice Std.U64) (matrix : Slice Std.U64) (d : Std.Usize)
  (stride : Std.Usize) (i : Std.Usize) (p : Std.U64) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i1 ← row * d
    let i2 ← i1 + k
    let i3 ← Slice.index_usize matrix i2
    let i4 ← row * stride
    let i5 ← i - i4
    let i6 ← k * stride
    let i7 ← i5 + i6
    let i8 ← Slice.index_usize x i7
    let i9 ← kernel.mulm i3 i8 p
    let i10 ← sum + i9
    let sum1 ← i10 % p
    ok (cont (iter1, sum1))

/-- [graupel_fhe::weights::axis_entry]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.axis_entry_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (matrix : Slice Std.U64) (d : Std.Usize) (stride : Std.Usize) (i : Std.Usize)
  (p : Std.U64) (row : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => weights.axis_entry_loop.body x matrix d stride i p
      row iter1 sum1)
    (iter, sum)

/-- [graupel_fhe::weights::axis_entry]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.axis_entry
  (x : Slice Std.U64) (matrix : Slice Std.U64) (d : Std.Usize)
  (stride : Std.Usize) (i : Std.Usize) (p : Std.U64) :
  Result Std.U64
  := do
  let i1 ← i / stride
  let row ← i1 % d
  weights.axis_entry_loop { start := 0#usize, «end» := d } x matrix d stride i
    p row 0#u64

/-- [graupel_fhe::weights::axis]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.axis_loop.body
  (x : Slice Std.U64) (matrix : Slice Std.U64) (d : Std.Usize)
  (stride : Std.Usize) (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← weights.axis_entry x matrix d stride i p
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [graupel_fhe::weights::axis]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.axis_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (matrix : Slice Std.U64) (d : Std.Usize) (stride : Std.Usize) (p : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => weights.axis_loop.body x matrix d stride p iter1
      out1)
    (iter, out)

/-- [graupel_fhe::weights::axis]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.axis
  (x : Slice Std.U64) (matrix : Slice Std.U64) (d : Std.Usize)
  (stride : Std.Usize) (p : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U64 plaintext.ROWS
  weights.axis_loop { start := 0#usize, «end» := plaintext.ROWS } x matrix d
    stride p out

/-- [graupel_fhe::weights::dual_values]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.dual_values_loop.body
  (w : Array Std.I64 240#usize) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some r =>
    let i ← Array.index_usize w r
    let i1 ← lift (UScalar.hcast .I64 p)
    let i2 ← i + i1
    let i3 ← lift (IScalar.hcast .U64 i2)
    let i4 ← i3 % p
    let x1 ← alloc.vec.Vec.push x i4
    ok (cont (iter1, x1))

/-- [graupel_fhe::weights::dual_values]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.dual_values_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.I64 240#usize)
  (p : Std.U64) (x : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, x1) => weights.dual_values_loop.body w p iter1 x1)
    (iter, x)

/-- [graupel_fhe::weights::dual_values]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.dual_values
  (matrices : Array (alloc.vec.Vec Std.U64) 3#usize)
  (w : Array Std.I64 240#usize) (p : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let x := alloc.vec.Vec.with_capacity Std.U64 plaintext.ROWS
  let x1 ←
    weights.dual_values_loop { start := 0#usize, «end» := plaintext.ROWS } w p
      x
  let s := alloc.vec.Vec.deref x1
  let v ← Array.index_usize matrices 0#usize
  let s1 := alloc.vec.Vec.deref v
  let x2 ← weights.axis s s1 4#usize 60#usize p
  let s2 := alloc.vec.Vec.deref x2
  let v1 ← Array.index_usize matrices 1#usize
  let s3 := alloc.vec.Vec.deref v1
  let x3 ← weights.axis s2 s3 6#usize 10#usize p
  let s4 := alloc.vec.Vec.deref x3
  let v2 ← Array.index_usize matrices 2#usize
  let s5 := alloc.vec.Vec.deref v2
  weights.axis s4 s5 10#usize 1#usize p

/-- [graupel_fhe::weights::inverse_matrix]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.inverse_matrix_loop.body
  (r : Std.Usize) (w : Std.U64) (p : Std.U64) (d : Std.Usize) («over» : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k / d
    let i1 ← k % d
    let i2 ← i + i1
    let e ← kernel.power_of_generator r i2
    let i3 ← r - e
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← kernel.powm w i4 p
    let i6 ← i5 + p
    let i7 ← i6 - 1#u64
    let i8 ← kernel.mulm i7 «over» p
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1))

/-- [graupel_fhe::weights::inverse_matrix]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.inverse_matrix_loop
  (iter : core.ops.range.Range Std.Usize) (r : Std.Usize) (w : Std.U64)
  (p : Std.U64) (d : Std.Usize) («over» : Std.U64) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => weights.inverse_matrix_loop.body r w p d «over» iter1
      out1)
    (iter, out)

/-- [graupel_fhe::weights::inverse_matrix]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.inverse_matrix
  (r : Std.Usize) (w : Std.U64) (p : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let d ← r - 1#usize
  let i ← lift (UScalar.cast .U64 r)
  let «over» ← kernel.invm i p
  let i1 ← d * d
  weights.inverse_matrix_loop { start := 0#usize, «end» := i1 } r w p d «over»
    (alloc.vec.Vec.new Std.U64)

/-- [graupel_fhe::weights::inverse_matrices]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.inverse_matrices
  (p : Std.U64) : Result (Array (alloc.vec.Vec Std.U64) 3#usize) := do
  let s ←
    lift (Array.to_slice (Array.make 3#usize [ 5#usize, 7#usize, 11#usize ]))
  let t ← kernel.Tables.new s p
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
      t.omega 0#usize
  let v ← weights.inverse_matrix 5#usize i p
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
      t.omega 1#usize
  let v1 ← weights.inverse_matrix 7#usize i1 p
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
      t.omega 2#usize
  let v2 ← weights.inverse_matrix 11#usize i2 p
  ok (Array.make 3#usize [ v, v1, v2 ])

/-- [graupel_fhe::weights::basis_value]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.basis_value
  (roots : Slice (Array Std.U64 2#usize)) (z : Std.Usize) (q : Std.Usize)
  (r : Std.Usize) :
  Result (Array Std.U64 2#usize)
  := do
  let i ← q / 10#usize
  let i1 ← 2#usize * i
  let i2 ← 1#usize + i1
  let i3 ← r / 60#usize
  let i4 ← i2 + i3
  let i5 ← kernel.power_of_generator 5#usize i4
  let zeta5 ← 77#usize * i5
  let i6 ← 2#usize * z
  let i7 ← r / 10#usize
  let i8 ← i7 % 6#usize
  let i9 ← i6 + i8
  let i10 ← kernel.power_of_generator 7#usize i9
  let zeta7 ← 55#usize * i10
  let i11 ← q % 10#usize
  let i12 ← r % 10#usize
  let i13 ← i11 + i12
  let i14 ← kernel.power_of_generator 11#usize i13
  let zeta11 ← 35#usize * i14
  let i15 ← zeta5 + zeta7
  let i16 ← i15 + zeta11
  let i17 ← i16 % 385#usize
  Slice.index_usize roots i17

/-- [graupel_fhe::weights::basis_sum]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.basis_sum_loop.body
  (roots : Slice (Array Std.U64 2#usize)) (z : Std.Usize)
  (places : Slice Std.Usize) (coordinate : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize places i
    let a ← weights.basis_value roots z i1 r
    let i2 ← Array.index_usize a coordinate
    let i3 ← sum + i2
    let i4 ← plaintext.P4
    let sum1 ← i3 % i4
    ok (cont (iter1, sum1))

/-- [graupel_fhe::weights::basis_sum]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.basis_sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (roots : Slice (Array Std.U64 2#usize)) (z : Std.Usize)
  (places : Slice Std.Usize) (coordinate : Std.Usize) (r : Std.Usize)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => weights.basis_sum_loop.body roots z places coordinate
      r iter1 sum1)
    (iter, sum)

/-- [graupel_fhe::weights::basis_sum]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.basis_sum
  (roots : Slice (Array Std.U64 2#usize)) (z : Std.Usize)
  (places : Slice Std.Usize) (coordinate : Std.Usize) (r : Std.Usize) :
  Result Std.U64
  := do
  let i := Slice.len places
  weights.basis_sum_loop { start := 0#usize, «end» := i } roots z places
    coordinate r 0#u64

/-- [graupel_fhe::weights::nearest::SHIFT]
    Source: 'graupel/fhe/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.weights.nearest.SHIFT : Result Std.I128 := 1#i128 <<< 23#i32

/-- [graupel_fhe::weights::nearest]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.nearest (y : Std.I64) : Result Std.I64 := do
  let i ← lift (IScalar.cast .I128 y)
  let i1 ← plaintext.P4
  let i2 ← lift (UScalar.hcast .I128 i1)
  let i3 ← weights.nearest.SHIFT
  let i4 ← i3 * i2
  let i5 ← i + i4
  let i6 ← 2#i128 * i5
  let i7 ← plaintext.P4
  let i8 ← lift (UScalar.hcast .I128 i7)
  let i9 ← i6 + i8
  let positive ← lift (IScalar.hcast .U128 i9)
  let i10 ← plaintext.P4
  let i11 ← lift (UScalar.cast .U128 i10)
  let i12 ← 2#u128 * i11
  let i13 ← positive / i12
  let i14 ← lift (UScalar.hcast .I64 i13)
  let i15 ← weights.nearest.SHIFT
  let i16 ← lift (IScalar.cast .I64 i15)
  i14 - i16

/-- [graupel_fhe::weights::times_basis::LOG]
    Source: 'graupel/fhe/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.weights.times_basis.LOG : Array Std.Usize 5#usize :=
  Array.make 5#usize [ 0#usize, 0#usize, 1#usize, 3#usize, 2#usize ]

/-- [graupel_fhe::weights::times_basis]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.times_basis_loop.body
  (t : Array Std.I64 4#usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 4#usize)
  (constant : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    4#usize) × Std.I64) ((Array Std.I64 4#usize) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, constant))
  | some i =>
    let i1 ← kernel.power_of_generator 5#usize i
    let i2 ← kernel.power_of_generator 5#usize a
    let i3 ← i1 + i2
    let e ← i3 % 5#usize
    if e = 0#usize
    then
      let constant1 ← Array.index_usize t i
      ok (cont (iter1, out, constant1))
    else
      let i4 ← Array.index_usize t i
      let i5 ← Array.index_usize weights.times_basis.LOG e
      let a1 ← Array.update out i5 i4
      ok (cont (iter1, a1, constant))

/-- [graupel_fhe::weights::times_basis]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.times_basis_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.I64 4#usize)
  (a : Std.Usize) (out : Array Std.I64 4#usize) (constant : Std.I64) :
  Result ((Array Std.I64 4#usize) × Std.I64)
  := do
  loop
    (fun (iter1, out1, constant1) => weights.times_basis_loop.body t a iter1
      out1 constant1)
    (iter, out, constant)

/-- [graupel_fhe::weights::times_basis]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.times_basis
  (t : Array Std.I64 4#usize) (a : Std.Usize) :
  Result (Array Std.I64 4#usize)
  := do
  let out := Array.repeat 4#usize 0#i64
  let (out1, constant) ←
    weights.times_basis_loop { start := 0#usize, «end» := 4#usize } t a out
      0#i64
  let i ← Array.index_usize out1 0#usize
  let i1 ← i - constant
  let i2 ← Array.index_usize out1 1#usize
  let i3 ← i2 - constant
  let i4 ← Array.index_usize out1 2#usize
  let i5 ← i4 - constant
  let i6 ← Array.index_usize out1 3#usize
  let i7 ← i6 - constant
  ok (Array.make 4#usize [ i1, i3, i5, i7 ])

/-- [graupel_fhe::weights::transposed]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.transposed_loop.body
  (t : Array Std.I64 4#usize) (x : Array Std.I64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    4#usize)) (Array Std.I64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let c ← weights.times_basis t a
    let i ← Array.index_usize x 0#usize
    let i1 ← Array.index_usize c 0#usize
    let i2 ← i * i1
    let i3 ← Array.index_usize x 1#usize
    let i4 ← Array.index_usize c 1#usize
    let i5 ← i3 * i4
    let i6 ← i2 + i5
    let i7 ← Array.index_usize x 2#usize
    let i8 ← Array.index_usize c 2#usize
    let i9 ← i7 * i8
    let i10 ← i6 + i9
    let i11 ← Array.index_usize x 3#usize
    let i12 ← Array.index_usize c 3#usize
    let i13 ← i11 * i12
    let i14 ← i10 + i13
    let a1 ← Array.update out a i14
    ok (cont (iter1, a1))

/-- [graupel_fhe::weights::transposed]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.transposed_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.I64 4#usize)
  (x : Array Std.I64 4#usize) (out : Array Std.I64 4#usize) :
  Result (Array Std.I64 4#usize)
  := do
  loop
    (fun (iter1, out1) => weights.transposed_loop.body t x iter1 out1)
    (iter, out)

/-- [graupel_fhe::weights::transposed]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.transposed
  (t : Array Std.I64 4#usize) (x : Array Std.I64 4#usize) :
  Result (Array Std.I64 4#usize)
  := do
  let out := Array.repeat 4#usize 0#i64
  weights.transposed_loop { start := 0#usize, «end» := 4#usize } t x out

/-- [graupel_fhe::weights::COFACTOR_4]
    Source: 'graupel/fhe/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.weights.COFACTOR_4 : Array Std.I64 4#usize :=
  Array.make 4#usize [
    (-806786)#i64, (-529061)#i64, (-806786)#i64, (-529061)#i64
    ]

/-- [graupel_fhe::weights::PI_4]
    Source: 'graupel/fhe/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.weights.PI_4 : Array Std.I64 4#usize :=
  Array.make 4#usize [
    (-529061)#i64, (-806786)#i64, (-529061)#i64, (-806786)#i64
    ]

/-- [graupel_fhe::weights::short]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.short
  (x : Array Std.I64 4#usize) : Result (Array Std.I64 4#usize) := do
  let y ← weights.transposed weights.COFACTOR_4 x
  let i ← Array.index_usize y 0#usize
  let i1 ← weights.nearest i
  let i2 ← Array.index_usize y 1#usize
  let i3 ← weights.nearest i2
  let i4 ← Array.index_usize y 2#usize
  let i5 ← weights.nearest i4
  let i6 ← Array.index_usize y 3#usize
  let i7 ← weights.nearest i6
  let near ←
    weights.transposed weights.PI_4 (Array.make 4#usize [ i1, i3, i5, i7 ])
  let i8 ← Array.index_usize x 0#usize
  let i9 ← Array.index_usize near 0#usize
  let i10 ← i8 - i9
  let i11 ← Array.index_usize x 1#usize
  let i12 ← Array.index_usize near 1#usize
  let i13 ← i11 - i12
  let i14 ← Array.index_usize x 2#usize
  let i15 ← Array.index_usize near 2#usize
  let i16 ← i14 - i15
  let i17 ← Array.index_usize x 3#usize
  let i18 ← Array.index_usize near 3#usize
  let i19 ← i17 - i18
  ok (Array.make 4#usize [ i10, i13, i16, i19 ])

/-- [graupel_fhe::weights::shorten]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.shorten_loop.body
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.I64 240#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    240#usize)) (Array Std.I64 240#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some t =>
    let i ← Array.index_usize w t
    let i1 ← 60#usize + t
    let i2 ← Array.index_usize w i1
    let i3 ← 120#usize + t
    let i4 ← Array.index_usize w i3
    let i5 ← 180#usize + t
    let i6 ← Array.index_usize w i5
    let x ← weights.short (Array.make 4#usize [ i, i2, i4, i6 ])
    let i7 ← Array.index_usize x 0#usize
    let w1 ← Array.update w t i7
    let i8 ← Array.index_usize x 1#usize
    let i9 ← 60#usize + t
    let w2 ← Array.update w1 i9 i8
    let i10 ← Array.index_usize x 2#usize
    let i11 ← 120#usize + t
    let w3 ← Array.update w2 i11 i10
    let i12 ← Array.index_usize x 3#usize
    let i13 ← 180#usize + t
    let a ← Array.update w3 i13 i12
    ok (cont (iter1, a))

/-- [graupel_fhe::weights::shorten]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.shorten_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.I64 240#usize) :
  Result (Array Std.I64 240#usize)
  := do
  loop
    (fun (iter1, w1) => weights.shorten_loop.body iter1 w1)
    (iter, w)

/-- [graupel_fhe::weights::shorten]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.shorten
  (w : Array Std.I64 240#usize) : Result (Array Std.I64 240#usize) := do
  let i ← plaintext.ROWS / 4#usize
  weights.shorten_loop { start := 0#usize, «end» := i } w

/-- [graupel_fhe::weights::inverse]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.inverse (a : Std.U64) : Result Std.U64 := do
  let i ← plaintext.P - 1#u64
  let i1 ← i * plaintext.P
  let i2 ← i1 * plaintext.P
  let i3 ← i2 * plaintext.P
  let i4 ← i3 - 1#u64
  let i5 ← plaintext.P4
  kernel.powm a i4 i5

/-- [graupel_fhe::weights::DELTA_OVER_THETA]
    Source: 'graupel/fhe/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.weights.DELTA_OVER_THETA : Std.U64 := 340837298064#u64

/-- [graupel_fhe::weights::COFACTOR_VALUE]
    Source: 'graupel/fhe/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.weights.COFACTOR_VALUE : Std.U64 := 1335847#u64

/-- [graupel_fhe::weights::weights]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.weights_loop0.body
  (iter : core.ops.range.Range Std.Usize) (q : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some i =>
    let i1 ← Array.index_usize opening.PRIMES i
    let i2 ← plaintext.P4
    let q1 ← kernel.mulm q i1 i2
    ok (cont (iter1, q1))

/-- [graupel_fhe::weights::weights]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (q : Std.U64) : Result Std.U64 := do
  loop
    (fun (iter1, q1) => weights.weights_loop0.body iter1 q1)
    (iter, q)

/-- [graupel_fhe::weights::weights]: loop body 1:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.weights_loop1.body
  (roots : Slice (Array Std.U64 2#usize)) (z : Std.Usize)
  (places : Slice Std.Usize) (coordinate : Std.Usize) (k : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.I64 240#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    240#usize)) (Array Std.I64 240#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some r =>
    let i ← weights.basis_sum roots z places coordinate r
    let i1 ← plaintext.P4
    let i2 ← kernel.mulm i k i1
    let i3 ← lift (UScalar.hcast .I64 i2)
    let a ← Array.update w r i3
    ok (cont (iter1, a))

/-- [graupel_fhe::weights::weights]: loop 1:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.weights_loop1
  (iter : core.ops.range.Range Std.Usize)
  (roots : Slice (Array Std.U64 2#usize)) (z : Std.Usize)
  (places : Slice Std.Usize) (coordinate : Std.Usize) (k : Std.U64)
  (w : Array Std.I64 240#usize) :
  Result (Array Std.I64 240#usize)
  := do
  loop
    (fun (iter1, w1) => weights.weights_loop1.body roots z places coordinate k
      iter1 w1)
    (iter, w)

/-- [graupel_fhe::weights::weights]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.weights
  (roots : Slice (Array Std.U64 2#usize)) (z : Std.Usize)
  (places : Slice Std.Usize) (coordinate : Std.Usize) (scale : Std.U64)
  (factor : Std.U64) :
  Result (Array Std.I64 240#usize)
  := do
  let q ←
    weights.weights_loop0 { start := 0#usize, «end» := opening.LIMBS } 1#u64
  let unit ←
    if coordinate = 0#usize
    then ok 1#u64
    else ok weights.DELTA_OVER_THETA
  let i ← plaintext.P4
  let i1 ← kernel.mulm weights.COFACTOR_VALUE factor i
  let i2 ← plaintext.P4
  let «over» ← kernel.mulm i1 unit i2
  let i3 ← plaintext.P4
  let i4 ← i3 - q
  let i5 ← plaintext.P4
  let i6 ← kernel.mulm i4 scale i5
  let i7 ← weights.inverse «over»
  let i8 ← plaintext.P4
  let k ← kernel.mulm i6 i7 i8
  let w := Array.repeat 240#usize 0#i64
  let w1 ←
    weights.weights_loop1 { start := 0#usize, «end» := plaintext.ROWS } roots z
      places coordinate k w
  weights.shorten w1

/-- [graupel_fhe::weights::NONCE_FACTOR]
    Source: 'graupel/fhe/src/weights.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.weights.NONCE_FACTOR : Std.U64 := 117630092161#u64

/-- [graupel_fhe::weights::nonce_weights]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.nonce_weights
  (roots : Slice (Array Std.U64 2#usize)) (k : Std.Usize) (j : Std.Usize) :
  Result (Array Std.I64 240#usize)
  := do
  let «at» ← generator.nonce_place k j
  let a ← generator.NONCE_SCALE
  let i ← if j < 5#usize
          then ok 0#usize
          else ok 1#usize
  let scale ← Array.index_usize a i
  let s ← lift (Array.to_slice (Array.make 1#usize [ «at».place ]))
  weights.weights roots 0#usize s «at».coordinate scale weights.NONCE_FACTOR

/-- [graupel_fhe::weights::times]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.times
  (x : Array Std.U64 2#usize) (y : Array Std.U64 2#usize) :
  Result (Array Std.U64 2#usize)
  := do
  let i ← Array.index_usize x 1#usize
  let i1 ← Array.index_usize y 1#usize
  let i2 ← plaintext.P4
  let i3 ← kernel.mulm i i1 i2
  let i4 ← plaintext.P4
  let seven ← kernel.mulm 7#u64 i3 i4
  let i5 ← Array.index_usize x 0#usize
  let i6 ← Array.index_usize y 0#usize
  let i7 ← plaintext.P4
  let i8 ← kernel.mulm i5 i6 i7
  let i9 ← i8 + seven
  let i10 ← plaintext.P4
  let i11 ← i9 % i10
  let i12 ← Array.index_usize x 0#usize
  let i13 ← Array.index_usize y 1#usize
  let i14 ← plaintext.P4
  let i15 ← kernel.mulm i12 i13 i14
  let i16 ← Array.index_usize x 1#usize
  let i17 ← Array.index_usize y 0#usize
  let i18 ← plaintext.P4
  let i19 ← kernel.mulm i16 i17 i18
  let i20 ← i15 + i19
  let i21 ← plaintext.P4
  let i22 ← i20 % i21
  ok (Array.make 2#usize [ i11, i22 ])

/-- [graupel_fhe::weights::power]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.power_loop.body
  (x : Array Std.U64 2#usize) (e : Std.U128)
  (iter : core.ops.range.Range Std.U32) (y : Array Std.U64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (Array Std.U64
    2#usize)) (Array Std.U64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done y)
  | some i =>
    let y1 ← weights.times y y
    let i1 ← 127#u32 - i
    let i2 ← e >>> i1
    let i3 ← lift (i2 &&& 1#u128)
    if i3 = 1#u128
    then let y2 ← weights.times y1 x
         ok (cont (iter1, y2))
    else ok (cont (iter1, y1))

/-- [graupel_fhe::weights::power]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.power_loop
  (iter : core.ops.range.Range Std.U32) (x : Array Std.U64 2#usize)
  (e : Std.U128) (y : Array Std.U64 2#usize) :
  Result (Array Std.U64 2#usize)
  := do
  loop
    (fun (iter1, y1) => weights.power_loop.body x e iter1 y1)
    (iter, y)

/-- [graupel_fhe::weights::power]:
    Source: 'graupel/fhe/src/weights.rs' -/
@[reducible]
def _root_.graupel_fhe.weights.power
  (x : Array Std.U64 2#usize) (e : Std.U128) :
  Result (Array Std.U64 2#usize)
  := do
  weights.power_loop { start := 0#u32, «end» := 128#u32 } x e
    (Array.make 2#usize [ 1#u64, 0#u64 ])

/-- [graupel_fhe::weights::roots]: loop body 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.weights.roots_loop.body
  (root : Array Std.U64 2#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 2#usize)) (x : Array Std.U64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize)) × (Array Std.U64 2#usize)) (alloc.vec.Vec (Array Std.U64
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out x
    let x1 ← weights.times x root
    ok (cont (iter1, out1, x1))

/-- [graupel_fhe::weights::roots]: loop 0:
    Source: 'graupel/fhe/src/weights.rs' -/
@[rust_loop]
def _root_.graupel_fhe.weights.roots_loop
  (iter : core.ops.range.Range Std.Usize) (root : Array Std.U64 2#usize)
  (out : alloc.vec.Vec (Array Std.U64 2#usize)) (x : Array Std.U64 2#usize) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, out1, x1) => weights.roots_loop.body root iter1 out1 x1)
    (iter, out, x)

/-- [graupel_fhe::weights::roots]:
    Source: 'graupel/fhe/src/weights.rs' -/
def _root_.graupel_fhe.weights.roots : Result (alloc.vec.Vec (Array Std.U64 2#usize)) := do
  let i ← plaintext.P * plaintext.P
  let i1 ← i * plaintext.P
  let p3 ← lift (UScalar.cast .U128 i1)
  let i2 ← 3#u128 * 512#u128
  let i3 ← i2 * p3
  let i4 ← i3 * p3
  let root ← weights.power (Array.make 2#usize [ 7#u64, 1#u64 ]) i4
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 2#usize) 385#usize
  weights.roots_loop { start := 0#usize, «end» := 385#usize } root out
    (Array.make 2#usize [ 1#u64, 0#u64 ])

end graupel_fhe
