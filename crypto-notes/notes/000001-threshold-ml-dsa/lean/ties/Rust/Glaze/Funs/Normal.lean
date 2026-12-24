-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Fixed
import Rust.Glaze.Funs.Tables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::normal::negative]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.negative (x : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.hcast .I64 x)
  let i1 ← i >>> 63#i32
  let i2 ← lift (IScalar.hcast .U64 i1)
  core.hint.black_box i2

/-- [glaze::normal::zero]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.zero (x : Std.U64) : Result Std.U64 := do
  let i ← lift (~~~ x)
  let i1 ← lift (core.num.U64.wrapping_sub x 1#u64)
  let i2 ← lift (i &&& i1)
  normal.negative i2

/-- [glaze::normal::NORMAL_FRAC]
    Source: 'glaze/core/src/normal.rs' -/
@[global_simps, irreducible] def _root_.glaze.normal.NORMAL_FRAC : Std.U32 := 80#u32

/-- [glaze::normal::WIDE]
    Source: 'glaze/core/src/normal.rs' -/
@[global_simps, irreducible] def _root_.glaze.normal.WIDE : Std.U32 := 112#u32

/-- [glaze::normal::narrow]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.narrow (x : Std.I128) (bits : Std.U32) : Result Std.I128 := do
  let i ← normal.WIDE - bits
  let i1 ← i - 1#u32
  let i2 ← 1#i128 <<< i1
  let i3 ← x + i2
  let i4 ← normal.WIDE - bits
  i3 >>> i4

/-- [glaze::normal::widen]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.widen (mask : Std.U64) : Result Std.I128 := do
  let i ← lift (UScalar.hcast .I64 mask)
  ok (IScalar.cast .I128 i)

/-- [glaze::normal::PIECES]
    Source: 'glaze/core/src/normal.rs' -/
@[global_simps, irreducible] def _root_.glaze.normal.PIECES : Std.Usize := 7#usize

/-- [glaze::normal::TERMS]
    Source: 'glaze/core/src/normal.rs' -/
@[global_simps, irreducible] def _root_.glaze.normal.TERMS : Std.Usize := 32#usize

/-- [glaze::normal::gather]: loop body 1:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.gather_loop0_loop0.body
  (rows : Array (Array Std.I128 32#usize) 7#usize) (i : Std.Usize)
  (m : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.I128 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    32#usize)) (Array Std.I128 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some j =>
    let a ← Array.index_usize rows i
    let i1 ← Array.index_usize a j
    let i2 ← lift (m &&& i1)
    let i3 ← Array.index_usize c j
    let i4 ← lift (i3 ||| i2)
    let a1 ← Array.update c j i4
    ok (cont (iter1, a1))

/-- [glaze::normal::gather]: loop 1:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.gather_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 32#usize)
  (rows : Array (Array Std.I128 32#usize) 7#usize) (i : Std.Usize)
  (m : Std.I128) :
  Result (Array Std.I128 32#usize)
  := do
  loop
    (fun (iter1, c1) => normal.gather_loop0_loop0.body rows i m iter1 c1)
    (iter, c)

/-- [glaze::normal::gather]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.gather_loop0.body
  (rows : Array (Array Std.I128 32#usize) 7#usize)
  (here : Array Std.U64 7#usize) (on : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    32#usize)) (Array Std.I128 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize here i
    let i2 ← lift (i1 &&& on)
    let i3 ← core.hint.black_box i2
    let m ← normal.widen i3
    let c1 ←
      normal.gather_loop0_loop0 { start := 0#usize, «end» := normal.TERMS } c
        rows i m
    ok (cont (iter1, c1))

/-- [glaze::normal::gather]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.gather_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 32#usize)
  (rows : Array (Array Std.I128 32#usize) 7#usize)
  (here : Array Std.U64 7#usize) (on : Std.U64) :
  Result (Array Std.I128 32#usize)
  := do
  loop
    (fun (iter1, c1) => normal.gather_loop0.body rows here on iter1 c1)
    (iter, c)

/-- [glaze::normal::gather]:
    Source: 'glaze/core/src/normal.rs' -/
@[reducible]
def _root_.glaze.normal.gather
  (c : Array Std.I128 32#usize)
  (rows : Array (Array Std.I128 32#usize) 7#usize)
  (here : Array Std.U64 7#usize) (on : Std.U64) :
  Result (Array Std.I128 32#usize)
  := do
  normal.gather_loop0 { start := 0#usize, «end» := normal.PIECES } c rows here
    on

/-- [glaze::normal::pick]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.pick
  (mask : Std.U64) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (a ^^^ b)
  let i1 ← lift (mask &&& i)
  ok (b ^^^ i1)

/-- [glaze::normal::normalize]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.normalize_loop.body
  (iter : core.ops.range.Range Std.I32) (q : Array Std.U64 3#usize)
  (k : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.U64 3#usize)
    × Std.U64) (Std.U64 × (Array Std.U64 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (k, q))
  | some i =>
    let c ← 32#u64 >>> i
    let i1 ← Array.index_usize q 2#usize
    let i2 ← 64#u64 - c
    let i3 ← i1 >>> i2
    let z ← normal.zero i3
    let i4 ← Array.index_usize q 2#usize
    let i5 ← i4 <<< c
    let i6 ← Array.index_usize q 1#usize
    let i7 ← 64#u64 - c
    let i8 ← i6 >>> i7
    let i9 ← lift (i5 ||| i8)
    let i10 ← Array.index_usize q 2#usize
    let i11 ← normal.pick z i9 i10
    let q1 ← Array.update q 2#usize i11
    let i12 ← Array.index_usize q1 1#usize
    let i13 ← i12 <<< c
    let i14 ← Array.index_usize q1 0#usize
    let i15 ← 64#u64 - c
    let i16 ← i14 >>> i15
    let i17 ← lift (i13 ||| i16)
    let i18 ← Array.index_usize q1 1#usize
    let i19 ← normal.pick z i17 i18
    let q2 ← Array.update q1 1#usize i19
    let i20 ← Array.index_usize q2 0#usize
    let i21 ← i20 <<< c
    let i22 ← Array.index_usize q2 0#usize
    let i23 ← normal.pick z i21 i22
    let a ← Array.update q2 0#usize i23
    let i24 ← lift (z &&& c)
    let k1 ← k + i24
    ok (cont (iter1, a, k1))

/-- [glaze::normal::normalize]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.normalize_loop
  (iter : core.ops.range.Range Std.I32) (q : Array Std.U64 3#usize)
  (k : Std.U64) :
  Result (Std.U64 × (Array Std.U64 3#usize))
  := do
  loop
    (fun (iter1, q1, k1) => normal.normalize_loop.body iter1 q1 k1)
    (iter, q, k)

/-- [glaze::normal::normalize]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.normalize
  (q : Array Std.U64 3#usize) :
  Result (Std.U64 × (Array Std.U64 3#usize))
  := do
  let i ← Array.index_usize q 2#usize
  let z ← normal.zero i
  let i1 ← Array.index_usize q 1#usize
  let i2 ← Array.index_usize q 2#usize
  let i3 ← normal.pick z i1 i2
  let q1 ← Array.update q 2#usize i3
  let i4 ← Array.index_usize q1 0#usize
  let i5 ← Array.index_usize q1 1#usize
  let i6 ← normal.pick z i4 i5
  let q2 ← Array.update q1 1#usize i6
  let i7 ← lift (~~~ z)
  let i8 ← Array.index_usize q2 0#usize
  let i9 ← lift (i8 &&& i7)
  let a ← Array.update q2 0#usize i9
  let k ← lift (z &&& 64#u64)
  normal.normalize_loop { start := 0#i32, «end» := 6#i32 } a k

/-- [glaze::normal::mul_wide]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.mul_wide (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let i ← lift (IScalar.hcast .U128 a)
  let i1 ← lift (IScalar.hcast .U128 b)
  let (hi, lo) ← fixed.wide_mul i i1
  let i2 ← a >>> 64#i32
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← normal.negative i3
  let i5 ← normal.widen i4
  let over_a ← lift (i5 &&& b)
  let i6 ← b >>> 64#i32
  let i7 ← lift (IScalar.hcast .U64 i6)
  let i8 ← normal.negative i7
  let i9 ← normal.widen i8
  let over_b ← lift (i9 &&& a)
  let i10 ← lift (IScalar.hcast .U128 over_a)
  let i11 ← lift (core.num.U128.wrapping_sub hi i10)
  let i12 ← lift (IScalar.hcast .U128 over_b)
  let hi1 ← lift (core.num.U128.wrapping_sub i11 i12)
  let i13 ← 128#u32 - normal.WIDE
  let i14 ← hi1 <<< i13
  let i15 ← lo >>> normal.WIDE
  let i16 ← lift (i14 ||| i15)
  ok (UScalar.hcast .I128 i16)

/-- [glaze::normal::chebyshev]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.chebyshev_loop.body
  (c : Slice Std.I128) (t : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (b : Array Std.I128 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    2#usize)) (Array Std.I128 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some i =>
    let i1 := Slice.len c
    let i2 ← i1 - i
    let i3 ← Slice.index_usize c i2
    let i4 ← 2#i128 * t
    let i5 ← Array.index_usize b 0#usize
    let i6 ← normal.mul_wide i4 i5
    let i7 ← i3 + i6
    let i8 ← Array.index_usize b 1#usize
    let i9 ← i7 - i8
    let i10 ← Array.index_usize b 0#usize
    ok (cont (iter1, Array.make 2#usize [ i9, i10 ]))

/-- [glaze::normal::chebyshev]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.chebyshev_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice Std.I128) (t : Std.I128)
  (b : Array Std.I128 2#usize) :
  Result (Array Std.I128 2#usize)
  := do
  loop
    (fun (iter1, b1) => normal.chebyshev_loop.body c t iter1 b1)
    (iter, b)

/-- [glaze::normal::chebyshev]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.chebyshev
  (c : Slice Std.I128) (t : Std.I128) : Result Std.I128 := do
  let b := Array.repeat 2#usize 0#i128
  let i := Slice.len c
  let b1 ← normal.chebyshev_loop { start := 1#usize, «end» := i } c t b
  let i1 ← Slice.index_usize c 0#usize
  let i2 ← Array.index_usize b1 0#usize
  let i3 ← normal.mul_wide t i2
  let i4 ← i1 + i3
  let i5 ← Array.index_usize b1 1#usize
  i4 - i5

/-- [glaze::normal::locate]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.locate_loop.body
  (k : Std.U64) (l : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (here : Array Std.U64 7#usize) (t : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    7#usize) × Std.I128) ((Array Std.U64 7#usize) × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (here, t))
  | some i =>
    let i1 ← lift (k ||| 1#u64)
    let i2 ← i1 >>> i
    let i3 ← lift (i2 ^^^ 1#u64)
    let i4 ← normal.zero i3
    let here1 ← Array.update here i i4
    let i5 ← Array.index_usize here1 i
    let i6 ← normal.widen i5
    let i7 ← 2#i128 * l
    let i8 ← i7 >>> i
    let i9 ← lift (i6 &&& i8)
    let t1 ← lift (t ||| i9)
    ok (cont (iter1, here1, t1))

/-- [glaze::normal::locate]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.locate_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.U64) (l : Std.I128)
  (here : Array Std.U64 7#usize) (t : Std.I128) :
  Result ((Array Std.U64 7#usize) × Std.I128)
  := do
  loop
    (fun (iter1, here1, t1) => normal.locate_loop.body k l iter1 here1 t1)
    (iter, here, t)

/-- [glaze::normal::locate]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.locate
  (q : Array Std.U64 3#usize) :
  Result ((Array Std.U64 7#usize) × Std.I128)
  := do
  let (k, q1) ← normal.normalize q
  let i ← Array.index_usize q1 2#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← i1 <<< 64#i32
  let i3 ← Array.index_usize q1 1#usize
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← lift (i2 ||| i4)
  let i6 ← 126#u32 - normal.WIDE
  let i7 ← i5 >>> i6
  let i8 ← lift (UScalar.hcast .I128 i7)
  let i9 ← 3#i128 <<< normal.WIDE
  let x ← i8 - i9
  let i10 ← lift (UScalar.hcast .I128 k)
  let i11 ← i10 <<< normal.WIDE
  let s ← lift (Array.to_slice tables.LOG2)
  let i12 ← normal.chebyshev s x
  let l ← i11 + i12
  let here := Array.repeat 7#usize 0#u64
  let (here1, t) ←
    normal.locate_loop { start := 0#usize, «end» := normal.PIECES } k l here
      0#i128
  let i13 ← 3#i128 <<< normal.WIDE
  let i14 ← t - i13
  ok (here1, i14)

/-- [glaze::normal::standard_at]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.standard_at_loop.body
  (iter : core.ops.range.Range Std.Usize) (q : Array Std.U64 3#usize)
  (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize) × Std.U128) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some w =>
    let i ← Array.index_usize q w
    let i1 ← lift (UScalar.cast .U128 i)
    let t ← i1 + carry
    let i2 ← lift (UScalar.cast .U64 t)
    let a ← Array.update q w i2
    let carry1 ← t >>> 64#i32
    ok (cont (iter1, a, carry1))

/-- [glaze::normal::standard_at]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.standard_at_loop
  (iter : core.ops.range.Range Std.Usize) (q : Array Std.U64 3#usize)
  (carry : Std.U128) :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, q1, carry1) => normal.standard_at_loop.body iter1 q1 carry1)
    (iter, q, carry)

/-- [glaze::normal::standard_at]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.standard_at (x : Array Std.U64 3#usize) : Result Std.I128 := do
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← Array.index_usize x 2#usize
  let i3 ← core.num.U64.MAX >>> 1#i32
  let i4 ← lift (i2 &&& i3)
  let q ←
    normal.standard_at_loop { start := 0#usize, «end» := 3#usize }
      (Array.make 3#usize [ i, i1, i4 ]) 1#u128
  let (here, t) ← normal.locate q
  let c := Array.repeat 32#usize 0#i128
  let c1 ← normal.gather c tables.NORMAL here core.num.U64.MAX
  let i5 ← Array.index_usize x 2#usize
  let i6 ← normal.negative i5
  let minus ← normal.widen i6
  let s ← lift (Array.to_slice c1)
  let i7 ← normal.chebyshev s t
  let i8 ← normal.narrow i7 normal.NORMAL_FRAC
  let i9 ← lift (i8 ^^^ minus)
  i9 - minus

/-- [glaze::normal::standard]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.standard_loop.body
  (d : draw.Draw) :
  Result (ControlFlow draw.Draw (draw.Draw × (Array Std.U64 3#usize)))
  := do
  let (i, d1) ← draw.Draw.u64 d
  let (i1, d2) ← draw.Draw.u64 d1
  let (i2, d3) ← draw.Draw.u64 d2
  let i3 ← Array.index_usize (Array.make 3#usize [ i, i1, i2 ]) 2#usize
  let i4 ← i3 <<< 1#i32
  let i5 ← Array.index_usize (Array.make 3#usize [ i, i1, i2 ]) 1#usize
  let i6 ← i5 >>> 32#i32
  let i7 ← lift (i4 ||| i6)
  let i8 ← normal.zero i7
  let b ← ct.open core.core.marker.CopyBool (i8 = 0#u64)
  if b
  then ok (done (d3, Array.make 3#usize [ i, i1, i2 ]))
  else ok (cont d3)

/-- [glaze::normal::standard]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.standard_loop
  (d : draw.Draw) : Result (draw.Draw × (Array Std.U64 3#usize)) := do
  loop
    (fun d1 => normal.standard_loop.body d1)
    d

/-- [glaze::normal::standard]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.standard (d : draw.Draw) : Result (Std.I128 × draw.Draw) := do
  let (d1, x) ← normal.standard_loop d
  let i ← normal.standard_at x
  ok (i, d1)

/-- [glaze::normal::vector_wide]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.vector_wide_loop.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.I128)) ((alloc.vec.Vec Std.I128) × draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, d))
  | some _ =>
    let (i, d1) ← normal.standard d
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, d1, out1))

/-- [glaze::normal::vector_wide]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.vector_wide_loop
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I128) :
  Result ((alloc.vec.Vec Std.I128) × draw.Draw)
  := do
  loop
    (fun (iter1, d1, out1) => normal.vector_wide_loop.body iter1 d1 out1)
    (iter, d, out)

/-- [glaze::normal::vector_wide]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.vector_wide
  (d : draw.Draw) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.I128) × draw.Draw)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I128 n
  normal.vector_wide_loop { start := 0#usize, «end» := n } d out

/-- [glaze::normal::wide]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.wide (d : draw.Draw) : Result (Std.U128 × draw.Draw) := do
  let (hi, d1) ← draw.Draw.u64 d
  let (lo, d2) ← draw.Draw.u64 d1
  let i ← lift (UScalar.cast .U128 hi)
  let i1 ← i <<< 64#i32
  let i2 ← lift (UScalar.cast .U128 lo)
  let i3 ← lift (i1 ||| i2)
  ok (i3, d2)

/-- [glaze::normal::level]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.level_loop.body
  (high : Std.U64) (base : Array Std.U64 3#usize)
  (part : Array Std.U64 3#usize) (less : Array Std.U64 3#usize)
  (iter : core.ops.range.Range Std.Usize) (q : Array Std.U64 3#usize)
  (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize) × Std.U128) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some w =>
    let i ← Array.index_usize base w
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← Array.index_usize part w
    let i3 ← lift (i2 ^^^ high)
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i1 + i4
    let i6 ← Array.index_usize less w
    let i7 ← lift (~~~ high)
    let i8 ← lift (i6 ^^^ i7)
    let i9 ← lift (UScalar.cast .U128 i8)
    let i10 ← i5 + i9
    let t ← i10 + carry
    let i11 ← lift (UScalar.cast .U64 t)
    let a ← Array.update q w i11
    let carry1 ← t >>> 64#i32
    ok (cont (iter1, a, carry1))

/-- [glaze::normal::level]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.level_loop
  (iter : core.ops.range.Range Std.Usize) (high : Std.U64)
  (base : Array Std.U64 3#usize) (part : Array Std.U64 3#usize)
  (less : Array Std.U64 3#usize) (q : Array Std.U64 3#usize) (carry : Std.U128)
  :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, q1, carry1) => normal.level_loop.body high base part less
      iter1 q1 carry1)
    (iter, q, carry)

/-- [glaze::normal::level]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.level
  (s : Std.U64) (u : Std.U128) (high : Std.U64) :
  Result (Array Std.U64 3#usize)
  := do
  let i ← lift (core.num.U64.wrapping_sub 30#u64 s)
  let top ← normal.negative i
  let i1 ← 63#u64 - s
  let i2 ← 32#u64 * s
  let i3 ← lift (core.num.U64.wrapping_sub 1024#u64 i2)
  let i4 ← 32#u64 * s
  let i5 ← normal.pick high i3 i4
  let a ← normal.pick top i1 i5
  let i6 ← normal.zero s
  let i7 ← 1#u64 <<< 50#i32
  let i8 ← lift (i6 &&& i7)
  let i9 ← a <<< 54#i32
  let i10 ← lift (UScalar.cast .U64 u)
  let i11 ← i10 <<< 54#i32
  let i12 ← lift (UScalar.cast .U64 u)
  let i13 ← i12 <<< 59#i32
  let i14 ← normal.pick top i11 i13
  let i15 ← u >>> 10#i32
  let i16 ← lift (UScalar.cast .U64 i15)
  let i17 ← u >>> 5#i32
  let i18 ← lift (UScalar.cast .U64 i17)
  let i19 ← normal.pick top i16 i18
  let i20 ← u >>> 74#i32
  let i21 ← lift (UScalar.cast .U64 i20)
  let i22 ← u >>> 69#i32
  let i23 ← lift (UScalar.cast .U64 i22)
  let i24 ← normal.pick top i21 i23
  let i25 ← normal.zero s
  let i26 ← lift (s ^^^ 62#u64)
  let i27 ← normal.zero i26
  let «end» ← lift (i25 ||| i27)
  let i28 ← u >>> 14#i32
  let i29 ← lift (UScalar.cast .U64 i28)
  let i30 ← lift (i29 &&& «end»)
  let i31 ← u >>> 78#i32
  let i32 ← lift (UScalar.cast .U64 i31)
  let i33 ← lift (i32 &&& «end»)
  let q := Array.repeat 3#usize 0#u64
  normal.level_loop { start := 0#usize, «end» := 3#usize } high
    (Array.make 3#usize [ 0#u64, i8, i9 ])
    (Array.make 3#usize [ i14, i19, i24 ])
    (Array.make 3#usize [ i30, i33, 0#u64 ]) q 1#u128

/-- [glaze::normal::radius_at]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.radius_at (s : Std.Usize) (u : Std.U128) : Result Std.I128 := do
  let i ← lift (UScalar.cast .U64 s)
  let i1 ← lift (core.num.U64.wrapping_sub 15#u64 i)
  let high ← normal.negative i1
  let i2 ← lift (UScalar.cast .U64 s)
  let a ← normal.level i2 u high
  let (here, t) ← normal.locate a
  let c := Array.repeat 32#usize 0#i128
  let i3 ← lift (~~~ high)
  let c1 ← normal.gather c tables.RADIUS_LOW here i3
  let c2 ← normal.gather c1 tables.RADIUS_HIGH here high
  let s1 ← lift (Array.to_slice c2)
  let i4 ← normal.chebyshev s1 t
  normal.narrow i4 fixed.FRAC

/-- [glaze::normal::radius]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.radius
  (d : draw.Draw) (s : Std.Usize) : Result (Std.I128 × draw.Draw) := do
  let (i, d1) ← normal.wide d
  let i1 ← normal.radius_at s i
  ok (i1, d1)

/-- [glaze::normal::ROUND_DEVIATION]
    Source: 'glaze/core/src/normal.rs' -/
@[global_simps, irreducible] def _root_.glaze.normal.ROUND_DEVIATION : Std.I128 := 16#i128

/-- [glaze::normal::REACH]
    Source: 'glaze/core/src/normal.rs' -/
@[global_simps, irreducible]
def _root_.glaze.normal.REACH : Result Std.I128 := 14#i128 * normal.ROUND_DEVIATION

/-- [glaze::normal::PLACES]
    Source: 'glaze/core/src/normal.rs' -/
@[global_simps, irreducible]
def _root_.glaze.normal.PLACES : Result Std.Usize := do
  let i ← normal.REACH
  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 ← 2#usize * i1
  i2 + 1#usize

/-- [glaze::normal::{glaze::normal::Rounder}::new]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.Rounder.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U128)
  (acc : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × Std.U128) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← lift (UScalar.hcast .I128 i)
    let i2 ← normal.REACH
    let y ← i1 - i2
    let i3 ← -. y
    let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdI128 y i3
    let i5 ← lift (IScalar.hcast .Usize i4)
    let i6 ← Array.index_usize tables.ROUND i5
    let acc1 ← acc + i6
    let sums1 ← alloc.vec.Vec.push sums acc1
    ok (cont (iter1, sums1, acc1))

/-- [glaze::normal::{glaze::normal::Rounder}::new]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.Rounder.new_loop
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U128)
  (acc : Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, sums1, acc1) => normal.Rounder.new_loop.body iter1 sums1 acc1)
    (iter, sums, acc)

/-- [glaze::normal::{glaze::normal::Rounder}::new]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.Rounder.new : Result normal.Rounder := do
  let i ← normal.PLACES
  let sums := alloc.vec.Vec.with_capacity Std.U128 i
  let i1 ← normal.PLACES
  let sums1 ←
    normal.Rounder.new_loop { start := 0#usize, «end» := i1 } sums 0#u128
  ok { sums := sums1 }

/-- [glaze::normal::{glaze::normal::Rounder}::place]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.Rounder.place_loop.body
  (self : normal.Rounder) (u : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done above)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        self.sums i
    let (_, b) ← lift (core.num.U128.overflowing_sub u i1)
    let i2 ← lift (UScalar.cast_fromBool .U64 b)
    let above1 ← above + i2
    ok (cont (iter1, above1))

/-- [glaze::normal::{glaze::normal::Rounder}::place]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.Rounder.place_loop
  (iter : core.ops.range.Range Std.Usize) (self : normal.Rounder)
  (u : Std.U128) (above : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, above1) => normal.Rounder.place_loop.body self u iter1 above1)
    (iter, above)

/-- [glaze::normal::{glaze::normal::Rounder}::place]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.Rounder.place
  (self : normal.Rounder) (u : Std.U128) : Result Std.U64 := do
  let i ← normal.PLACES
  let above ←
    normal.Rounder.place_loop { start := 0#usize, «end» := i } self u 0#u64
  let i1 ← normal.PLACES
  let i2 ← lift (UScalar.cast .U64 i1)
  i2 - above

/-- [glaze::normal::{glaze::normal::Rounder}::round]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.Rounder.round_loop.body
  (self : normal.Rounder) (f : Std.I128) (d : draw.Draw) :
  Result (ControlFlow draw.Draw (draw.Draw × Std.I128))
  := do
  let (i, d1) ← normal.wide d
  let place ← normal.Rounder.place self i
  let i1 ← lift (UScalar.hcast .I128 place)
  let i2 ← normal.REACH
  let y ← i1 - i2
  let i3 ← 2#i128 * y
  let i4 ← lift (core.num.I128.wrapping_mul i3 f)
  let i5 ← fixed.mul f f
  let i6 ← i4 - i5
  let i7 ← normal.WIDE - fixed.FRAC
  let i8 ← i7 - 8#u32
  let t ← i6 <<< i8
  let s ← lift (Array.to_slice tables.KEEP)
  let i9 ← normal.chebyshev s t
  let i10 ← normal.WIDE - fixed.FRAC
  let i11 ← i9 >>> i10
  let i12 ← normal.PLACES
  let i13 ← lift (UScalar.cast .U64 i12)
  let i14 ← lift (place ^^^ i13)
  let i15 ← normal.zero i14
  let i16 ← lift (~~~ i15)
  let i17 ← normal.widen i16
  let keep ← lift (i11 &&& i17)
  let (i18, d2) ← draw.Draw.u64 d1
  let i19 ← lift (UScalar.hcast .I128 i18)
  let b ← ct.open core.core.marker.CopyBool (i19 < keep)
  if b
  then ok (done (d2, y))
  else ok (cont d2)

/-- [glaze::normal::{glaze::normal::Rounder}::round]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.Rounder.round_loop
  (self : normal.Rounder) (d : draw.Draw) (f : Std.I128) :
  Result (draw.Draw × Std.I128)
  := do
  loop
    (fun d1 => normal.Rounder.round_loop.body self f d1)
    d

/-- [glaze::normal::{glaze::normal::Rounder}::round]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.Rounder.round
  (self : normal.Rounder) (d : draw.Draw) (c : Std.I128) :
  Result (Std.I64 × draw.Draw)
  := do
  let i ← fixed.ONE
  let i1 ← i / 2#i128
  let i2 ← c + i1
  let base ← i2 >>> fixed.FRAC
  let i3 ← base <<< fixed.FRAC
  let f ← c - i3
  let (d1, y) ← normal.Rounder.round_loop self d f
  let i4 ← base + y
  let i5 ← lift (IScalar.cast .I64 i4)
  ok (i5, d1)

/-- [glaze::normal::vector]: loop body 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop_body]
def _root_.glaze.normal.vector_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) out
        i
    let i2 ← normal.NORMAL_FRAC - fixed.FRAC
    let i3 ← i2 - 1#u32
    let i4 ← 1#i128 <<< i3
    let i5 ← i1 + i4
    let i6 ← normal.NORMAL_FRAC - fixed.FRAC
    let i7 ← i5 >>> i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        out i
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [glaze::normal::vector]: loop 0:
    Source: 'glaze/core/src/normal.rs' -/
@[rust_loop]
def _root_.glaze.normal.vector_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => normal.vector_loop.body iter1 out1)
    (iter, out)

/-- [glaze::normal::vector]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.vector
  (d : draw.Draw) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.I128) × draw.Draw)
  := do
  let (out, d1) ← normal.vector_wide d n
  let out1 ← normal.vector_loop { start := 0#usize, «end» := n } out
  ok (out1, d1)

/-- [glaze::normal::{impl core::default::Default for glaze::normal::Rounder}::default]:
    Source: 'glaze/core/src/normal.rs' -/
def _root_.glaze.normal.Rounder.Insts.CoreDefaultDefault.default
  : Result normal.Rounder := do
  normal.Rounder.new

/-- Trait implementation: [glaze::normal::{impl core::default::Default for glaze::normal::Rounder}]
    Source: 'glaze/core/src/normal.rs' -/
@[reducible]
def _root_.glaze.normal.Rounder.Insts.CoreDefaultDefault : core.default.Default
  normal.Rounder := {
  default := normal.Rounder.Insts.CoreDefaultDefault.default
}

end glaze
