-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::slots::PARTS]
    Source: 'graupel/keygen/src/slots.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.slots.PARTS : Std.Usize := 4#usize

/-- [graupel_keygen::slots::fifth_roots]: loop body 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.fifth_roots_loop0_loop0.body
  (w : moulin_core.field.Fp) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some a =>
    let i ← r + a
    let i1 ← 1#u64 <<< i
    let i2 ← i1 % 5#u64
    let f ← moulin_core.field.Fp.pow w i2
    let row1 ← alloc.vec.Vec.push row f
    ok (cont (iter1, row1))

/-- [graupel_keygen::slots::fifth_roots]: loop 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.fifth_roots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : moulin_core.field.Fp)
  (r : Std.Usize) (row : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, row1) => slots.fifth_roots_loop0_loop0.body w r iter1 row1)
    (iter, row)

/-- [graupel_keygen::slots::fifth_roots]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.fifth_roots_loop0.body
  (w : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let row := alloc.vec.Vec.with_capacity moulin_core.field.Fp slots.PARTS
    let row1 ←
      slots.fifth_roots_loop0_loop0 { start := 0#usize, «end» := slots.PARTS }
        w r row
    let out1 ← alloc.vec.Vec.push out row1
    ok (cont (iter1, out1))

/-- [graupel_keygen::slots::fifth_roots]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.fifth_roots_loop0
  (iter : core.ops.range.Range Std.Usize) (w : moulin_core.field.Fp)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => slots.fifth_roots_loop0.body w iter1 out1)
    (iter, out)

/-- [graupel_keygen::slots::fifth_roots]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.fifth_roots
  (w : moulin_core.field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let out :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec moulin_core.field.Fp)
      slots.PARTS
  slots.fifth_roots_loop0 { start := 0#usize, «end» := slots.PARTS } w out

/-- [graupel_keygen::slots::POINTS]
    Source: 'graupel/keygen/src/slots.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.slots.POINTS : Std.Usize := 119#usize

/-- [graupel_keygen::slots::vandermonde]: loop body 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.vandermonde_loop0_loop0.body
  (z : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some d =>
    let i ← lift (UScalar.cast .U64 d)
    let f ← moulin_core.field.Fp.pow z i
    let row1 ← alloc.vec.Vec.push row f
    ok (cont (iter1, row1))

/-- [graupel_keygen::slots::vandermonde]: loop 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.vandermonde_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (z : moulin_core.field.Fp)
  (row : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, row1) => slots.vandermonde_loop0_loop0.body z iter1 row1)
    (iter, row)

/-- [graupel_keygen::slots::vandermonde]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.vandermonde_loop0.body
  (w : moulin_core.field.Fp) (degrees : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← lift (UScalar.cast .U64 k)
    let z ← moulin_core.field.Fp.pow w i
    let row := alloc.vec.Vec.with_capacity moulin_core.field.Fp degrees
    let row1 ←
      slots.vandermonde_loop0_loop0 { start := 0#usize, «end» := degrees } z
        row
    let out1 ← alloc.vec.Vec.push out row1
    ok (cont (iter1, out1))

/-- [graupel_keygen::slots::vandermonde]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.vandermonde_loop0
  (iter : core.ops.range.Range Std.Usize) (w : moulin_core.field.Fp)
  (degrees : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => slots.vandermonde_loop0.body w degrees iter1 out1)
    (iter, out)

/-- [graupel_keygen::slots::vandermonde]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.vandermonde
  (w : moulin_core.field.Fp) (degrees : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let out :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec moulin_core.field.Fp)
      slots.POINTS
  slots.vandermonde_loop0 { start := 0#usize, «end» := slots.POINTS } w degrees
    out

/-- [graupel_keygen::slots::entry]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.entry_loop.body
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) (i : Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let v ← Slice.index_usize a i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v l
    let v1 ← Slice.index_usize b l
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 j
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum f2
    ok (cont (iter1, sum1))

/-- [graupel_keygen::slots::entry]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.entry_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) (i : Std.Usize)
  (j : Std.Usize) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => slots.entry_loop.body a b i j iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::slots::entry]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.entry
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) (i : Std.Usize)
  (j : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i1 := Slice.len b
  slots.entry_loop { start := 0#usize, «end» := i1 } a b i j
    moulin_core.field.Fp.ZERO

/-- [graupel_keygen::slots::product]: loop body 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.product_loop0_loop0.body
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some j =>
    let f ← slots.entry a b i j
    let row1 ← alloc.vec.Vec.push row f
    ok (cont (iter1, row1))

/-- [graupel_keygen::slots::product]: loop 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) (i : Std.Usize)
  (row : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, row1) => slots.product_loop0_loop0.body a b i iter1 row1)
    (iter, row)

/-- [graupel_keygen::slots::product]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.product_loop0.body
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize b 0#usize
    let i1 := alloc.vec.Vec.len v
    let row := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
    let v1 ← Slice.index_usize b 0#usize
    let i2 := alloc.vec.Vec.len v1
    let row1 ←
      slots.product_loop0_loop0 { start := 0#usize, «end» := i2 } a b i row
    let out1 ← alloc.vec.Vec.push out row1
    ok (cont (iter1, out1))

/-- [graupel_keygen::slots::product]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.product_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => slots.product_loop0.body a b iter1 out1)
    (iter, out)

/-- [graupel_keygen::slots::product]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.product
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len a
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec moulin_core.field.Fp) i
  let i1 := Slice.len a
  slots.product_loop0 { start := 0#usize, «end» := i1 } a b out

/-- [graupel_keygen::slots::take_row]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.take_row_loop.body
  (r : Std.Usize) (f : moulin_core.field.Fp) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    moulin_core.field.Fp))) (Slice (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let v ← Slice.index_usize a r
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let v1 ← Slice.index_usize a «from»
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 j
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f3
    let (v2, index_mut_back) ← Slice.index_mut_usize a r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 j
    let v3 := index_mut_back1 f4
    let s := index_mut_back v3
    ok (cont (iter1, s))

/-- [graupel_keygen::slots::take_row]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.take_row_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) (r : Std.Usize)
  (f : moulin_core.field.Fp) («from» : Std.Usize) :
  Result (Slice (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, a1) => slots.take_row_loop.body r f «from» iter1 a1)
    (iter, a)

/-- [graupel_keygen::slots::take_row]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.take_row
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) (r : Std.Usize)
  (f : moulin_core.field.Fp) («from» : Std.Usize) :
  Result (Slice (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len a
  slots.take_row_loop { start := 0#usize, «end» := i } a r f «from»

/-- [graupel_keygen::slots::clear]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.clear_loop.body
  (col : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    moulin_core.field.Fp)) × (Slice (alloc.vec.Vec moulin_core.field.Fp)))
    ((Slice (alloc.vec.Vec moulin_core.field.Fp)) × (Slice (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some r =>
    let v ← Slice.index_usize a r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v col
    if r != col
    then
      let a1 ← slots.take_row a r f col
      let b1 ← slots.take_row b r f col
      ok (cont (iter1, a1, b1))
    else ok (cont (iter1, a, b))

/-- [graupel_keygen::slots::clear]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.clear_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) (col : Std.Usize) :
  Result ((Slice (alloc.vec.Vec moulin_core.field.Fp)) × (Slice (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, a1, b1) => slots.clear_loop.body col iter1 a1 b1)
    (iter, a, b)

/-- [graupel_keygen::slots::clear]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.clear
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (b : Slice (alloc.vec.Vec moulin_core.field.Fp)) (col : Std.Usize) :
  Result ((Slice (alloc.vec.Vec moulin_core.field.Fp)) × (Slice (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let i := Slice.len a
  slots.clear_loop { start := 0#usize, «end» := i } a b col

/-- [graupel_keygen::slots::scale_row]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.scale_row_loop.body
  (r : Std.Usize) (f : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    moulin_core.field.Fp))) (Slice (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let v ← Slice.index_usize a r
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f
    let (v1, index_mut_back) ← Slice.index_mut_usize a r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 j
    let v2 := index_mut_back1 f2
    let s := index_mut_back v2
    ok (cont (iter1, s))

/-- [graupel_keygen::slots::scale_row]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.scale_row_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) (r : Std.Usize)
  (f : moulin_core.field.Fp) :
  Result (Slice (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, a1) => slots.scale_row_loop.body r f iter1 a1)
    (iter, a)

/-- [graupel_keygen::slots::scale_row]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.scale_row
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) (r : Std.Usize)
  (f : moulin_core.field.Fp) :
  Result (Slice (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len a
  slots.scale_row_loop { start := 0#usize, «end» := i } a r f

/-- [graupel_keygen::slots::pivot]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.pivot_loop.body
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) (col : Std.Usize)
  (r : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len a
  if r < i
  then
    let v ← Slice.index_usize a r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v col
    let b ←
      moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
        moulin_core.field.Fp.ZERO
    if b
    then let r1 ← r + 1#usize
         ok (cont r1)
    else ok (done r)
  else ok (done r)

/-- [graupel_keygen::slots::pivot]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.pivot_loop
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) (col : Std.Usize)
  (r : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun r1 => slots.pivot_loop.body a col r1)
    r

/-- [graupel_keygen::slots::pivot]:
    Source: 'graupel/keygen/src/slots.rs' -/
@[reducible]
def _root_.graupel_keygen.slots.pivot
  (a : Slice (alloc.vec.Vec moulin_core.field.Fp)) (col : Std.Usize) :
  Result Std.Usize
  := do
  slots.pivot_loop a col col

/-- [graupel_keygen::slots::inverse]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.inverse_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (b : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.field.Fp)) b i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let v1 := index_mut_back1 moulin_core.field.Fp.ONE
    let b1 := index_mut_back v1
    ok (cont (iter1, b1))

/-- [graupel_keygen::slots::inverse]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.inverse_loop0
  (iter : core.ops.range.Range Std.Usize)
  (b : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, b1) => slots.inverse_loop0.body iter1 b1)
    (iter, b)

/-- [graupel_keygen::slots::inverse]: loop body 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.inverse_loop1.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (b : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some col =>
    let s := alloc.vec.Vec.deref a
    let r ← slots.pivot s col
    massert (r < n)
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let s2 ← core.slice.Slice.swap s1 col r
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut b)
    let s4 ← core.slice.Slice.swap s3 col r
    let a1 := deref_mut_back s2
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) a1 col
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v col
    let f1 ← moulin_core.field.Fp.inv f
    let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut a1)
    let s6 ← slots.scale_row s5 col f1
    let b1 := deref_mut_back1 s4
    let (s7, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut b1)
    let s8 ← slots.scale_row s7 col f1
    let a2 := deref_mut_back2 s6
    let (s9, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut a2)
    let b2 := deref_mut_back3 s8
    let (s10, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut b2)
    let (s11, s12) ← slots.clear s9 s10 col
    let b3 := deref_mut_back5 s12
    let a3 := deref_mut_back4 s11
    ok (cont (iter1, a3, b3))

/-- [graupel_keygen::slots::inverse]: loop 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.inverse_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) (n : Std.Usize)
  (b : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, a1, b1) => slots.inverse_loop1.body n iter1 a1 b1)
    (iter, a, b)

/-- [graupel_keygen::slots::inverse]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.inverse
  (a : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let n := alloc.vec.Vec.len a
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO n
  let b ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      moulin_core.field.Fp.Insts.CoreCloneClone) v n
  let b1 ← slots.inverse_loop0 { start := 0#usize, «end» := n } b
  slots.inverse_loop1 { start := 0#usize, «end» := n } a n b1

/-- [graupel_keygen::slots::CYCLOTOMIC]
    Source: 'graupel/keygen/src/slots.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.slots.CYCLOTOMIC : Array Std.I64 61#usize :=
  Array.make 61#usize [
    1#i64, (-1)#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 1#i64, (-1)#i64, 0#i64,
    0#i64, 1#i64, (-1)#i64, 0#i64, 1#i64, (-1)#i64, 0#i64, 0#i64, 1#i64,
    (-1)#i64, 0#i64, 1#i64, 0#i64, (-1)#i64, 0#i64, 1#i64, (-1)#i64, 0#i64,
    1#i64, 0#i64, (-1)#i64, 0#i64, 1#i64, 0#i64, (-1)#i64, 1#i64, 0#i64,
    (-1)#i64, 0#i64, 1#i64, 0#i64, (-1)#i64, 1#i64, 0#i64, 0#i64, (-1)#i64,
    1#i64, 0#i64, (-1)#i64, 1#i64, 0#i64, 0#i64, (-1)#i64, 1#i64, 0#i64, 0#i64,
    0#i64, 0#i64, 0#i64, (-1)#i64, 1#i64
    ]

/-- [graupel_keygen::slots::UNITS]
    Source: 'graupel/keygen/src/slots.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.slots.UNITS : Std.Usize := 60#usize

/-- [graupel_keygen::slots::take_multiple]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.take_multiple_loop.body
  («at» : Std.Usize) (c : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some f =>
    let i ← «at» + f
    let f1 ← Slice.index_usize x i
    let i1 ← Array.index_usize slots.CYCLOTOMIC f
    let f2 ← moulin_core.field.Fp.from_i64 i1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul c f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f3
    let i2 ← «at» + f
    let s ← Slice.update x i2 f4
    ok (cont (iter1, s))

/-- [graupel_keygen::slots::take_multiple]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.take_multiple_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  («at» : Std.Usize) (c : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => slots.take_multiple_loop.body «at» c iter1 x1)
    (iter, x)

/-- [graupel_keygen::slots::take_multiple]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.take_multiple
  (x : Slice moulin_core.field.Fp) («at» : Std.Usize)
  (c : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← slots.UNITS + 1#usize
  slots.take_multiple_loop { start := 0#usize, «end» := i } x «at» c

/-- [graupel_keygen::slots::reduced_power]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.reduced_power_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some high_first =>
    let i ← slots.POINTS - 1#usize
    let d ← i - high_first
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) x d
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let i1 ← d - slots.UNITS
    let s1 ← slots.take_multiple s i1 c
    let x1 := deref_mut_back s1
    ok (cont (iter1, x1))

/-- [graupel_keygen::slots::reduced_power]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.reduced_power_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => slots.reduced_power_loop.body iter1 x1)
    (iter, x)

/-- [graupel_keygen::slots::reduced_power]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.reduced_power
  (e : Std.Usize) : Result (alloc.vec.Vec moulin_core.field.Fp) := do
  let x ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO slots.POINTS
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) x e
  let i ← slots.POINTS - slots.UNITS
  let x1 := index_mut_back moulin_core.field.Fp.ONE
  let x2 ← slots.reduced_power_loop { start := 0#usize, «end» := i } x1
  alloc.vec.Vec.truncate Global x2 slots.UNITS

/-- [graupel_keygen::slots::reduced_powers]: loop body 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.reduced_powers_loop0_loop0.body
  (j : Std.Usize) (column : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) column d
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.field.Fp)) out d
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let v1 := index_mut_back1 f
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel_keygen::slots::reduced_powers]: loop 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.reduced_powers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) (j : Std.Usize)
  (column : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => slots.reduced_powers_loop0_loop0.body j column iter1
      out1)
    (iter, out)

/-- [graupel_keygen::slots::reduced_powers]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.reduced_powers_loop0.body
  (exponents : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize exponents j
    let column ← slots.reduced_power i
    let out1 ←
      slots.reduced_powers_loop0_loop0
        { start := 0#usize, «end» := slots.UNITS } out j column
    ok (cont (iter1, out1))

/-- [graupel_keygen::slots::reduced_powers]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.reduced_powers_loop0
  (iter : core.ops.range.Range Std.Usize) (exponents : Slice Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => slots.reduced_powers_loop0.body exponents iter1 out1)
    (iter, out)

/-- [graupel_keygen::slots::reduced_powers]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.reduced_powers
  (exponents : Slice Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len exponents
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      moulin_core.field.Fp.Insts.CoreCloneClone) v slots.UNITS
  let i1 := Slice.len exponents
  slots.reduced_powers_loop0 { start := 0#usize, «end» := i1 } exponents out

/-- [graupel_keygen::slots::GENERATOR]
    Source: 'graupel/keygen/src/slots.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.slots.GENERATOR : Std.I64 := 7#i64

/-- [graupel_keygen::slots::root]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.root (n : Std.U64) : Result moulin_core.field.Fp := do
  let f ← moulin_core.field.Fp.from_i64 slots.GENERATOR
  let i ← moulin_core.field.P
  let i1 ← i - 1#u64
  let i2 ← i1 / n
  moulin_core.field.Fp.pow f i2

/-- [graupel_keygen::slots::THREES]
    Source: 'graupel/keygen/src/slots.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.slots.THREES : Array Std.Usize 6#usize :=
  Array.make 6#usize [
    1#usize, 3#usize, 9#usize, 27#usize, 81#usize, 243#usize
    ]

/-- [graupel_keygen::slots::unit_exponent]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.unit_exponent (j : Std.Usize) : Result Std.Usize := do
  let i ← j / 10#usize
  let i1 ← Array.index_usize slots.THREES i
  let i2 ← 11#usize * i1
  let i3 ← j % 10#usize
  let i4 ← 1#usize <<< i3
  let i5 ← 7#usize * i4
  let i6 ← i2 + i5
  i6 % 77#usize

/-- [graupel_keygen::slots::maps]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.maps_loop0.body
  (iter : core.ops.range.Range Std.Usize) (units : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done units)
  | some j =>
    let i ← slots.unit_exponent j
    let units1 ← alloc.vec.Vec.push units i
    ok (cont (iter1, units1))

/-- [graupel_keygen::slots::maps]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.maps_loop0
  (iter : core.ops.range.Range Std.Usize) (units : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, units1) => slots.maps_loop0.body iter1 units1)
    (iter, units)

/-- [graupel_keygen::slots::maps]: loop body 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.maps_loop1.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some e => let all1 ← alloc.vec.Vec.push all e
              ok (cont (iter1, all1))

/-- [graupel_keygen::slots::maps]: loop 1:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.maps_loop1
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => slots.maps_loop1.body iter1 all1)
    (iter, all)

/-- [graupel_keygen::slots::maps]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.maps : Result slots.Maps := do
  let units := alloc.vec.Vec.with_capacity Std.Usize slots.UNITS
  let all := alloc.vec.Vec.with_capacity Std.Usize slots.POINTS
  let units1 ←
    slots.maps_loop0 { start := 0#usize, «end» := slots.UNITS } units
  let all1 ← slots.maps_loop1 { start := 0#usize, «end» := slots.POINTS } all
  let s := alloc.vec.Vec.deref units1
  let power ← slots.reduced_powers s
  let s1 := alloc.vec.Vec.deref all1
  let reduce ← slots.reduced_powers s1
  let w ← slots.root 120#u64
  let v ← slots.vandermonde w slots.UNITS
  let s2 := alloc.vec.Vec.deref v
  let s3 := alloc.vec.Vec.deref power
  let to_points ← slots.product s2 s3
  let v1 ← slots.inverse power
  let s4 := alloc.vec.Vec.deref v1
  let s5 := alloc.vec.Vec.deref reduce
  let v2 ← slots.product s4 s5
  let s6 := alloc.vec.Vec.deref v2
  let v3 ← slots.vandermonde w slots.POINTS
  let v4 ← slots.inverse v3
  let s7 := alloc.vec.Vec.deref v4
  let from_points ← slots.product s6 s7
  let f ← slots.root 5#u64
  let to_parts ← slots.fifth_roots f
  let v5 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      moulin_core.field.Fp.Insts.CoreCloneClone) to_parts
  let from_parts ← slots.inverse v5
  ok { to_points, from_points, to_parts, from_parts }

/-- [graupel_keygen::slots::runs]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.runs_loop.body
  (x : moulin_mpc.program.Wires) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wires)) (alloc.vec.Vec moulin_mpc.program.Wires))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← length * k
    let i1 ← k + 1#usize
    let i2 ← length * i1
    let w ← moulin_mpc.program.Wires.slice x i i2
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, out1))

/-- [graupel_keygen::slots::runs]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.runs_loop
  (iter : core.ops.range.Range Std.Usize) (x : moulin_mpc.program.Wires)
  (length : Std.Usize) (out : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (alloc.vec.Vec moulin_mpc.program.Wires)
  := do
  loop
    (fun (iter1, out1) => slots.runs_loop.body x length iter1 out1)
    (iter, out)

/-- [graupel_keygen::slots::runs]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.runs
  (x : moulin_mpc.program.Wires) (length : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.program.Wires)
  := do
  let i ← moulin_mpc.program.Wires.impl.len x
  let i1 ← i / length
  let out := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires i1
  let i2 ← moulin_mpc.program.Wires.impl.len x
  let i3 ← i2 / length
  slots.runs_loop { start := 0#usize, «end» := i3 } x length out

/-- [graupel_keygen::slots::ROW]
    Source: 'graupel/keygen/src/slots.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.slots.ROW : Std.Usize := 256#usize

/-- [graupel_keygen::slots::across]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.across_loop.body
  (x : Slice moulin_mpc.program.Wires) (length : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wires)) (alloc.vec.Vec moulin_mpc.program.Wires))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let w ← Slice.index_usize x r
    let i ← length * j
    let i1 ← j + 1#usize
    let i2 ← length * i1
    let w1 ← moulin_mpc.program.Wires.slice w i i2
    let out1 ← alloc.vec.Vec.push out w1
    ok (cont (iter1, out1))

/-- [graupel_keygen::slots::across]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.across_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_mpc.program.Wires)
  (length : Std.Usize) (j : Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (alloc.vec.Vec moulin_mpc.program.Wires)
  := do
  loop
    (fun (iter1, out1) => slots.across_loop.body x length j iter1 out1)
    (iter, out)

/-- [graupel_keygen::slots::across]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.across
  (x : Slice moulin_mpc.program.Wires) (length : Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.program.Wires)
  := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires i
  let i1 := Slice.len x
  slots.across_loop { start := 0#usize, «end» := i1 } x length j out

/-- [graupel_keygen::slots::weighted]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.weighted_loop.body
  (inputs : Slice moulin_mpc.program.Wires)
  (factors : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Input)) (alloc.vec.Vec moulin_mpc.program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some j =>
    let w ← Slice.index_usize inputs j
    let f ← Slice.index_usize factors j
    let f1 ← moulin_mpc.program.Factor.number f
    let lanes1 ←
      alloc.vec.Vec.push lanes ({ wires := w, factor := f1 } :
        moulin_mpc.program.Input)
    ok (cont (iter1, lanes1))

/-- [graupel_keygen::slots::weighted]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.weighted_loop
  (iter : core.ops.range.Range Std.Usize)
  (inputs : Slice moulin_mpc.program.Wires)
  (factors : Slice moulin_core.field.Fp)
  (lanes : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, lanes1) => slots.weighted_loop.body inputs factors iter1
      lanes1)
    (iter, lanes)

/-- [graupel_keygen::slots::weighted]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.weighted
  (program1 : moulin_mpc.program.Program)
  (inputs : Slice moulin_mpc.program.Wires)
  (factors : Slice moulin_core.field.Fp) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i := Slice.len inputs
  let lanes := alloc.vec.Vec.with_capacity moulin_mpc.program.Input i
  let i1 := Slice.len inputs
  let lanes1 ←
    slots.weighted_loop { start := 0#usize, «end» := i1 } inputs factors lanes
  let s := alloc.vec.Vec.deref lanes1
  moulin_mpc.program.Program.lanes program1 s

/-- [graupel_keygen::slots::each_weighted]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.each_weighted_loop.body
  (inputs : Slice moulin_mpc.program.Wires)
  (matrix : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (out : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    ((alloc.vec.Vec moulin_mpc.program.Wires) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, program1))
  | some k =>
    let v ← Slice.index_usize matrix k
    let s := alloc.vec.Vec.deref v
    let (w, program2) ← slots.weighted program1 inputs s
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, program2, out1))

/-- [graupel_keygen::slots::each_weighted]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.each_weighted_loop
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (inputs : Slice moulin_mpc.program.Wires)
  (matrix : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (out : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wires) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, program2, out1) => slots.each_weighted_loop.body inputs matrix
      iter1 program2 out1)
    (iter, program1, out)

/-- [graupel_keygen::slots::each_weighted]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.each_weighted
  (program1 : moulin_mpc.program.Program)
  (inputs : Slice moulin_mpc.program.Wires)
  (matrix : Slice (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wires) ×
    moulin_mpc.program.Program)
  := do
  let i := Slice.len matrix
  let out := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires i
  let i1 := Slice.len matrix
  slots.each_weighted_loop { start := 0#usize, «end» := i1 } program1 inputs
    matrix out

/-- [graupel_keygen::slots::from_points_main]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.from_points_main_loop.body
  (units : alloc.vec.Vec moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (at_roots : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, at_roots))
  | some r =>
    let s := alloc.vec.Vec.deref units
    let v ← slots.across s slots.ROW r
    let s1 := alloc.vec.Vec.deref v
    let (w, program2) ← moulin_mpc.program.Program.concat program1 s1
    let at_roots1 ← alloc.vec.Vec.push at_roots w
    ok (cont (iter1, program2, at_roots1))

/-- [graupel_keygen::slots::from_points_main]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.from_points_main_loop
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (units : alloc.vec.Vec moulin_mpc.program.Wires)
  (at_roots : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program2, at_roots1) => slots.from_points_main_loop.body units
      iter1 program2 at_roots1)
    (iter, program1, at_roots)

/-- [graupel_keygen::slots::from_points_main]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.from_points_main
  (program1 : moulin_mpc.program.Program) (maps : slots.Maps)
  (values : Slice moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let s := alloc.vec.Vec.deref maps.from_points
  let (units, program2) ← slots.each_weighted program1 values s
  let at_roots :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires slots.PARTS
  let (program3, at_roots1) ←
    slots.from_points_main_loop { start := 0#usize, «end» := slots.PARTS }
      program2 units at_roots
  let s1 := alloc.vec.Vec.deref at_roots1
  let s2 := alloc.vec.Vec.deref maps.from_parts
  let (parts, program4) ← slots.each_weighted program3 s1 s2
  let s3 := alloc.vec.Vec.deref parts
  let (slots1, program5) ← moulin_mpc.program.Program.concat program4 s3
  moulin_mpc.program.Program.map program5 slots1 moulin_mpc.maps.Map.InverseNtt

/-- [graupel_keygen::slots::points_main]: loop body 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.slots.points_main_loop.body
  (at_roots : alloc.vec.Vec moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (units : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, units))
  | some j =>
    let s := alloc.vec.Vec.deref at_roots
    let v ← slots.across s slots.ROW j
    let s1 := alloc.vec.Vec.deref v
    let (w, program2) ← moulin_mpc.program.Program.concat program1 s1
    let units1 ← alloc.vec.Vec.push units w
    ok (cont (iter1, program2, units1))

/-- [graupel_keygen::slots::points_main]: loop 0:
    Source: 'graupel/keygen/src/slots.rs' -/
@[rust_loop]
def _root_.graupel_keygen.slots.points_main_loop
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (at_roots : alloc.vec.Vec moulin_mpc.program.Wires)
  (units : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program2, units1) => slots.points_main_loop.body at_roots
      iter1 program2 units1)
    (iter, program1, units)

/-- [graupel_keygen::slots::points_main]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.points_main
  (program1 : moulin_mpc.program.Program) (maps : slots.Maps)
  (x : moulin_mpc.program.Wires) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wires) ×
    moulin_mpc.program.Program)
  := do
  let (slots1, program2) ←
    moulin_mpc.program.Program.map program1 x moulin_mpc.maps.Map.Ntt
  let i ← slots.ROW * slots.UNITS
  let v ← slots.runs slots1 i
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref maps.to_parts
  let (at_roots, program3) ← slots.each_weighted program2 s s1
  let units := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires slots.UNITS
  let (program4, units1) ←
    slots.points_main_loop { start := 0#usize, «end» := slots.UNITS } program3
      at_roots units
  let s2 := alloc.vec.Vec.deref units1
  let s3 := alloc.vec.Vec.deref maps.to_points
  slots.each_weighted program4 s2 s3

/-- [graupel_keygen::slots::from_points_small]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.from_points_small
  (program1 : moulin_mpc.program.Program) (maps : slots.Maps)
  (values : Slice moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let s := alloc.vec.Vec.deref maps.from_points
  let (units, program2) ← slots.each_weighted program1 values s
  let s1 := alloc.vec.Vec.deref units
  let (slots1, program3) ← moulin_mpc.program.Program.concat program2 s1
  moulin_mpc.program.Program.map program3 slots1 moulin_mpc.maps.Map.InverseNtt

/-- [graupel_keygen::slots::points_small]:
    Source: 'graupel/keygen/src/slots.rs' -/
def _root_.graupel_keygen.slots.points_small
  (program1 : moulin_mpc.program.Program) (maps : slots.Maps)
  (x : moulin_mpc.program.Wires) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wires) ×
    moulin_mpc.program.Program)
  := do
  let (slots1, program2) ←
    moulin_mpc.program.Program.map program1 x moulin_mpc.maps.Map.Ntt
  let v ← slots.runs slots1 slots.ROW
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref maps.to_points
  slots.each_weighted program2 s s1

end graupel_keygen
