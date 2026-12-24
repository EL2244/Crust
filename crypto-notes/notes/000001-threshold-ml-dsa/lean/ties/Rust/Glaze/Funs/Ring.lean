-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Fixed
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::ring::N]
    Source: 'glaze/core/src/ring.rs' -/
@[global_simps, irreducible] def _root_.glaze.ring.N : Std.Usize := 256#usize

/-- [glaze::ring::adjoint_int]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.adjoint_int_loop.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← ring.N - i
    let i2 ← Array.index_usize a i1
    let i3 ← -. i2
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [glaze::ring::adjoint_int]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.adjoint_int_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.adjoint_int_loop.body a iter1 out1)
    (iter, out)

/-- [glaze::ring::adjoint_int]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.adjoint_int
  (a : Array Std.I64 256#usize) : Result (Array Std.I64 256#usize) := do
  let out := Array.repeat 256#usize 0#i64
  let i ← Array.index_usize a 0#usize
  let a1 ← Array.update out 0#usize i
  ring.adjoint_int_loop { start := 1#usize, «end» := ring.N } a a1

/-- [glaze::ring::mul_sparse]: loop body 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_sparse_loop0_loop0.body
  (x : Array Std.I64 256#usize) (j : Std.Usize) (cj : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← cj * i1
    let i3 ← i + j
    let i4 ← Array.index_usize out i3
    let i5 ← i4 + i2
    let a ← Array.update out i3 i5
    ok (cont (iter1, a))

/-- [glaze::ring::mul_sparse]: loop 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_sparse_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (out : Array Std.I64 256#usize) (j : Std.Usize) (cj : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_sparse_loop0_loop0.body x j cj iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_sparse]: loop body 2:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_sparse_loop0_loop1.body
  (x : Array Std.I64 256#usize) (j : Std.Usize) (cj : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← cj * i1
    let i3 ← i + j
    let i4 ← i3 - ring.N
    let i5 ← Array.index_usize out i4
    let i6 ← i5 - i2
    let a ← Array.update out i4 i6
    ok (cont (iter1, a))

/-- [glaze::ring::mul_sparse]: loop 2:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_sparse_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (out : Array Std.I64 256#usize) (j : Std.Usize) (cj : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_sparse_loop0_loop1.body x j cj iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_sparse]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_sparse_loop0.body
  (c : Array Std.I64 256#usize) (x : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let cj ← Array.index_usize c j
    if cj = 0#i64
    then ok (cont (iter1, out))
    else
      let i ← ring.N - j
      let out1 ←
        ring.mul_sparse_loop0_loop0 { start := 0#usize, «end» := i } x out j cj
      let i1 ← ring.N - j
      let out2 ←
        ring.mul_sparse_loop0_loop1 { start := i1, «end» := ring.N } x out1 j
          cj
      ok (cont (iter1, out2))

/-- [glaze::ring::mul_sparse]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_sparse_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (x : Array Std.I64 256#usize) (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_sparse_loop0.body c x iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_sparse]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.mul_sparse
  (c : Array Std.I64 256#usize) (x : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i64
  ring.mul_sparse_loop0 { start := 0#usize, «end» := ring.N } c x out

/-- [glaze::ring::mul_ints]: loop body 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_ints_loop0_loop0.body
  (b : Array Std.I64 256#usize) (i : Std.Usize) (ai : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← i + j
    if i1 < ring.N
    then
      let i2 ← Array.index_usize b j
      let i3 ← lift (IScalar.cast .I128 i2)
      let i4 ← ai * i3
      let i5 ← i + j
      let i6 ← Array.index_usize out i5
      let i7 ← i6 + i4
      let a ← Array.update out i5 i7
      ok (cont (iter1, a))
    else
      let i2 ← Array.index_usize b j
      let i3 ← lift (IScalar.cast .I128 i2)
      let i4 ← ai * i3
      let i5 ← i + j
      let i6 ← i5 - ring.N
      let i7 ← Array.index_usize out i6
      let i8 ← i7 - i4
      let a ← Array.update out i6 i8
      ok (cont (iter1, a))

/-- [glaze::ring::mul_ints]: loop 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_ints_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.I64 256#usize)
  (out : Array Std.I128 256#usize) (i : Std.Usize) (ai : Std.I128) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_ints_loop0_loop0.body b i ai iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_ints]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_ints_loop0.body
  (a : Array Std.I64 256#usize) (b : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let ai ← lift (IScalar.cast .I128 i1)
    let out1 ←
      ring.mul_ints_loop0_loop0 { start := 0#usize, «end» := ring.N } b out i
        ai
    ok (cont (iter1, out1))

/-- [glaze::ring::mul_ints]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_ints_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (b : Array Std.I64 256#usize) (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_ints_loop0.body a b iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_ints]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.mul_ints
  (a : Array Std.I64 256#usize) (b : Array Std.I64 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i128
  ring.mul_ints_loop0 { start := 0#usize, «end» := ring.N } a b out

/-- [glaze::ring::WIDE]
    Source: 'glaze/core/src/ring.rs' -/
@[global_simps, irreducible] def _root_.glaze.ring.WIDE : Std.U32 := 96#u32

/-- [glaze::ring::mul_wide]: loop body 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_wide_loop0_loop0.body
  (a : Array Std.I128 256#usize) (b : Array Std.I128 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b j
    let p ← fixed.mul_shift i1 i2 ring.WIDE
    let i3 ← i + j
    if i3 < ring.N
    then
      let i4 ← i + j
      let i5 ← Array.index_usize out i4
      let i6 ← i5 + p
      let a1 ← Array.update out i4 i6
      ok (cont (iter1, a1))
    else
      let i4 ← i + j
      let i5 ← i4 - ring.N
      let i6 ← Array.index_usize out i5
      let i7 ← i6 - p
      let a1 ← Array.update out i5 i7
      ok (cont (iter1, a1))

/-- [glaze::ring::mul_wide]: loop 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 256#usize)
  (b : Array Std.I128 256#usize) (out : Array Std.I128 256#usize)
  (i : Std.Usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_wide_loop0_loop0.body a b i iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_wide]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_wide_loop0.body
  (a : Array Std.I128 256#usize) (b : Array Std.I128 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      ring.mul_wide_loop0_loop0 { start := 0#usize, «end» := ring.N } a b out i
    ok (cont (iter1, out1))

/-- [glaze::ring::mul_wide]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 256#usize)
  (b : Array Std.I128 256#usize) (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_wide_loop0.body a b iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_wide]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.mul_wide
  (a : Array Std.I128 256#usize) (b : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i128
  ring.mul_wide_loop0 { start := 0#usize, «end» := ring.N } a b out

/-- [glaze::ring::inverse_sqrt_step_wide]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.inverse_sqrt_step_wide_loop0.body
  (iter : core.slice.iter.IterMut Std.I128)
  (back : core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128)
  :
  Result (ControlFlow ((core.slice.iter.IterMut Std.I128) ×
    (core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128))
    (core.slice.iter.IterMut Std.I128))
  := do
  let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
  match o with
  | none => ok (done (let im := next_back iter1 none
                      back im))
  | some v =>
    let v1 ← -. v
    ok (cont (iter1, fun im => let im1 := next_back im (some v1)
                               back im1))

/-- [glaze::ring::inverse_sqrt_step_wide]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.inverse_sqrt_step_wide_loop0
  (iter : core.slice.iter.IterMut Std.I128)
  (back : core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128)
  :
  Result (core.slice.iter.IterMut Std.I128)
  := do
  loop
    (fun (iter1, back1) => ring.inverse_sqrt_step_wide_loop0.body iter1 back1)
    (iter, back)

/-- [glaze::ring::inverse_sqrt_step_wide]: loop body 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.inverse_sqrt_step_wide_loop1.body
  (iter : core.slice.iter.IterMut Std.I128)
  (back : core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128)
  :
  Result (ControlFlow ((core.slice.iter.IterMut Std.I128) ×
    (core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128))
    ((core.slice.iter.IterMut Std.I128) × (core.slice.iter.IterMut Std.I128 →
    core.slice.iter.IterMut Std.I128)))
  := do
  let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
  match o with
  | none => ok (done (iter1, fun im => let im1 := next_back im none
                                       back im1))
  | some v =>
    let v1 ← v >>> 1#i32
    ok (cont (iter1, fun im => let im1 := next_back im (some v1)
                               back im1))

/-- [glaze::ring::inverse_sqrt_step_wide]: loop 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.inverse_sqrt_step_wide_loop1
  (iter : core.slice.iter.IterMut Std.I128)
  (back : core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128)
  :
  Result ((core.slice.iter.IterMut Std.I128) × (core.slice.iter.IterMut
    Std.I128 → core.slice.iter.IterMut Std.I128))
  := do
  loop
    (fun (iter1, back1) => ring.inverse_sqrt_step_wide_loop1.body iter1 back1)
    (iter, back)

/-- [glaze::ring::inverse_sqrt_step_wide]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.inverse_sqrt_step_wide
  (b : Array Std.I128 256#usize) (r : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let a ← ring.mul_wide r r
  let d ← ring.mul_wide b a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut d)
  let (iter, iter_mut_back) ← core.slice.Slice.iter_mut s
  let back ← ring.inverse_sqrt_step_wide_loop0 iter (fun im => im)
  let i ← 3#i128 <<< ring.WIDE
  let s1 := iter_mut_back back
  let d1 := to_slice_mut_back s1
  let i1 ← Array.index_usize d1 0#usize
  let i2 ← i1 + i
  let d2 ← Array.update d1 0#usize i2
  let out ← ring.mul_wide r d2
  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut out)
  let (iter1, iter_mut_back1) ← core.slice.Slice.iter_mut s2
  let (im, back1) ← ring.inverse_sqrt_step_wide_loop1 iter1 (fun im1 => im1)
  let im1 := back1 im
  let s3 := iter_mut_back1 im1
  ok (to_slice_mut_back1 s3)

/-- [glaze::ring::inverse_step_wide]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.inverse_step_wide_loop.body
  (iter : core.slice.iter.IterMut Std.I128)
  (back : core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128)
  :
  Result (ControlFlow ((core.slice.iter.IterMut Std.I128) ×
    (core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128))
    (core.slice.iter.IterMut Std.I128))
  := do
  let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
  match o with
  | none => ok (done (let im := next_back iter1 none
                      back im))
  | some v =>
    let v1 ← -. v
    ok (cont (iter1, fun im => let im1 := next_back im (some v1)
                               back im1))

/-- [glaze::ring::inverse_step_wide]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.inverse_step_wide_loop
  (iter : core.slice.iter.IterMut Std.I128)
  (back : core.slice.iter.IterMut Std.I128 → core.slice.iter.IterMut Std.I128)
  :
  Result (core.slice.iter.IterMut Std.I128)
  := do
  loop
    (fun (iter1, back1) => ring.inverse_step_wide_loop.body iter1 back1)
    (iter, back)

/-- [glaze::ring::inverse_step_wide]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.inverse_step_wide
  (a : Array Std.I128 256#usize) (x : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let d ← ring.mul_wide a x
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut d)
  let (iter, iter_mut_back) ← core.slice.Slice.iter_mut s
  let back ← ring.inverse_step_wide_loop iter (fun im => im)
  let i ← 2#i128 <<< ring.WIDE
  let s1 := iter_mut_back back
  let d1 := to_slice_mut_back s1
  let i1 ← Array.index_usize d1 0#usize
  let i2 ← i1 + i
  let d2 ← Array.update d1 0#usize i2
  ring.mul_wide x d2

/-- [glaze::ring::sub]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.sub_loop.body
  (a : Array Std.I128 256#usize) (b : Array Std.I128 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← i1 - i2
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [glaze::ring::sub]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.sub_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 256#usize)
  (b : Array Std.I128 256#usize) (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.sub_loop.body a b iter1 out1)
    (iter, out)

/-- [glaze::ring::sub]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.sub
  (a : Array Std.I128 256#usize) (b : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i128
  ring.sub_loop { start := 0#usize, «end» := ring.N } a b out

/-- [glaze::ring::mul_int]: loop body 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_int_loop0_loop0.body
  (h : Array Std.I128 256#usize) (i : Std.Usize) (xi : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← Array.index_usize h j
    let p ← fixed.times xi i1
    let i2 ← i + j
    if i2 < ring.N
    then
      let i3 ← i + j
      let i4 ← Array.index_usize out i3
      let i5 ← i4 + p
      let a ← Array.update out i3 i5
      ok (cont (iter1, a))
    else
      let i3 ← i + j
      let i4 ← i3 - ring.N
      let i5 ← Array.index_usize out i4
      let i6 ← i5 - p
      let a ← Array.update out i4 i6
      ok (cont (iter1, a))

/-- [glaze::ring::mul_int]: loop 1:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_int_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.I128 256#usize)
  (out : Array Std.I128 256#usize) (i : Std.Usize) (xi : Std.I128) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_int_loop0_loop0.body h i xi iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_int]: loop body 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop_body]
def _root_.glaze.ring.mul_int_loop0.body
  (x : Array Std.I64 256#usize) (h : Array Std.I128 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize x i
    let xi ← lift (IScalar.cast .I128 i1)
    let out1 ←
      ring.mul_int_loop0_loop0 { start := 0#usize, «end» := ring.N } h out i xi
    ok (cont (iter1, out1))

/-- [glaze::ring::mul_int]: loop 0:
    Source: 'glaze/core/src/ring.rs' -/
@[rust_loop]
def _root_.glaze.ring.mul_int_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (h : Array Std.I128 256#usize) (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.mul_int_loop0.body x h iter1 out1)
    (iter, out)

/-- [glaze::ring::mul_int]:
    Source: 'glaze/core/src/ring.rs' -/
def _root_.glaze.ring.mul_int
  (x : Array Std.I64 256#usize) (h : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i128
  ring.mul_int_loop0 { start := 0#usize, «end» := ring.N } x h out

end glaze
