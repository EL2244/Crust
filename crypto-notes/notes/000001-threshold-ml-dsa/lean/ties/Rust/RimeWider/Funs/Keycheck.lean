-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Own
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Share
import Rust.RimeWider.Funs.Wide
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::keycheck::RANGE]
    Source: 'rime-wider/src/keycheck.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.keycheck.RANGE : Result Std.I64 := 1#i64 <<< 30#i32

/-- [rime_wider::keycheck::add_correlation]: loop body 0:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.add_correlation_loop0.body
  (x : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (clamped : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done clamped)
  | some j =>
    let v ← Array.index_usize x j
    let i ← keycheck.RANGE
    let lo ← -. i
    let hi ← keycheck.RANGE
    let i1 ← v - hi
    let i2 ← v - hi
    let i3 ← i2 >>> 63#i32
    let i4 ← lift (~~~ i3)
    let i5 ← lift (i1 &&& i4)
    let up ← v - i5
    let i6 ← lo - up
    let i7 ← lo - up
    let i8 ← i7 >>> 63#i32
    let i9 ← lift (~~~ i8)
    let i10 ← lift (i6 &&& i9)
    let i11 ← up + i10
    let a ← Array.update clamped j i11
    ok (cont (iter1, a))

/-- [rime_wider::keycheck::add_correlation]: loop 0:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.add_correlation_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (clamped : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, clamped1) => keycheck.add_correlation_loop0.body x iter1
      clamped1)
    (iter, clamped)

/-- [rime_wider::keycheck::add_correlation]: loop body 2:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.add_correlation_loop1_loop0.body
  (clamped : Array Std.I64 256#usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (up : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done up)
  | some j =>
    let i ← j + d
    let i1 ← Array.index_usize clamped i
    let i2 ← Array.index_usize clamped j
    let i3 ← i2 >>> 15#i32
    let i4 ← lift (core.num.I64.wrapping_mul i1 i3)
    let i5 ← lift (core.convert.num.FromI128I64.from i4)
    let i6 ← i5 <<< 15#i32
    let up1 ← lift (core.num.I128.wrapping_add up i6)
    let i7 ← j + d
    let i8 ← Array.index_usize clamped i7
    let i9 ← Array.index_usize clamped j
    let i10 ← lift (i9 &&& 32767#i64)
    let i11 ← lift (core.num.I64.wrapping_mul i8 i10)
    let i12 ← lift (core.convert.num.FromI128I64.from i11)
    let up2 ← lift (core.num.I128.wrapping_add up1 i12)
    ok (cont (iter1, up2))

/-- [rime_wider::keycheck::add_correlation]: loop 2:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.add_correlation_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (clamped : Array Std.I64 256#usize)
  (d : Std.Usize) (up : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, up1) => keycheck.add_correlation_loop1_loop0.body clamped d
      iter1 up1)
    (iter, up)

/-- [rime_wider::keycheck::add_correlation]: loop body 3:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.add_correlation_loop1_loop1.body
  (clamped : Array Std.I64 256#usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (down : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done down)
  | some j =>
    let i ← j + d
    let i1 ← i - 256#usize
    let i2 ← Array.index_usize clamped i1
    let i3 ← Array.index_usize clamped j
    let i4 ← i3 >>> 15#i32
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let i6 ← lift (core.convert.num.FromI128I64.from i5)
    let i7 ← i6 <<< 15#i32
    let down1 ← lift (core.num.I128.wrapping_add down i7)
    let i8 ← j + d
    let i9 ← i8 - 256#usize
    let i10 ← Array.index_usize clamped i9
    let i11 ← Array.index_usize clamped j
    let i12 ← lift (i11 &&& 32767#i64)
    let i13 ← lift (core.num.I64.wrapping_mul i10 i12)
    let i14 ← lift (core.convert.num.FromI128I64.from i13)
    let down2 ← lift (core.num.I128.wrapping_add down1 i14)
    ok (cont (iter1, down2))

/-- [rime_wider::keycheck::add_correlation]: loop 3:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.add_correlation_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (clamped : Array Std.I64 256#usize)
  (d : Std.Usize) (down : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, down1) => keycheck.add_correlation_loop1_loop1.body clamped d
      iter1 down1)
    (iter, down)

/-- [rime_wider::keycheck::add_correlation]: loop body 1:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.add_correlation_loop1.body
  (weight : Std.I128) (clamped : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some d =>
    let i ← 256#usize - d
    let up ←
      keycheck.add_correlation_loop1_loop0 { start := 0#usize, «end» := i }
        clamped d 0#i128
    let i1 ← 256#usize - d
    let down ←
      keycheck.add_correlation_loop1_loop1 { start := i1, «end» := 256#usize }
        clamped d 0#i128
    let i2 ← Array.index_usize a d
    let i3 ← lift (core.num.I128.wrapping_sub up down)
    let i4 ← lift (core.num.I128.wrapping_mul weight i3)
    let i5 ← lift (core.num.I128.wrapping_add i2 i4)
    let a1 ← Array.update a d i5
    ok (cont (iter1, a1))

/-- [rime_wider::keycheck::add_correlation]: loop 1:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.add_correlation_loop1
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I128)
  (a : Array Std.I128 128#usize) (clamped : Array Std.I64 256#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, a1) => keycheck.add_correlation_loop1.body weight clamped
      iter1 a1)
    (iter, a)

/-- [rime_wider::keycheck::add_correlation]:
    Source: 'rime-wider/src/keycheck.rs' -/
def _root_.rime_wider.keycheck.add_correlation
  (weight : Std.I128) (x : Array Std.I64 256#usize)
  (a : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  let clamped := Array.repeat 256#usize 0#i64
  let clamped1 ←
    keycheck.add_correlation_loop0 { start := 0#usize, «end» := 256#usize } x
      clamped
  keycheck.add_correlation_loop1 { start := 0#usize, «end» := 128#usize }
    weight a clamped1

/-- [rime_wider::keycheck::beyond]: loop body 1:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.beyond_loop0_loop0.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r l
    let i ← Array.index_usize a j
    let i1 ← keycheck.RANGE
    let i2 ← i1 - i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r l
    let i3 ← Array.index_usize a1 j
    let i4 ← keycheck.RANGE
    let i5 ← i4 + i3
    let i6 ← lift (i2 ||| i5)
    let out1 ← lift (out ||| i6)
    ok (cont (iter1, out1))

/-- [rime_wider::keycheck::beyond]: loop 1:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.beyond_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (out : Std.I64) (l : Std.Usize)
  :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => keycheck.beyond_loop0_loop0.body r l iter1 out1)
    (iter, out)

/-- [rime_wider::keycheck::beyond]: loop body 0:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.beyond_loop0.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      keycheck.beyond_loop0_loop0 { start := 0#usize, «end» := 256#usize } r
        out l
    ok (cont (iter1, out1))

/-- [rime_wider::keycheck::beyond]: loop 0:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.beyond_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => keycheck.beyond_loop0.body r iter1 out1)
    (iter, out)

/-- [rime_wider::keycheck::beyond]:
    Source: 'rime-wider/src/keycheck.rs' -/
def _root_.rime_wider.keycheck.beyond
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) : Result Std.U64 := do
  let i := alloc.vec.Vec.len r
  let out ← keycheck.beyond_loop0 { start := 0#usize, «end» := i } r 0#i64
  let i1 ← out >>> 63#i32
  let i2 ← lift (IScalar.hcast .U64 i1)
  core.hint.black_box i2

/-- [rime_wider::keycheck::matched]: loop body 0:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.matched_loop0.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some l =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r l
    let a2 ← keycheck.add_correlation 1#i128 a1 a
    ok (cont (iter1, a2))

/-- [rime_wider::keycheck::matched]: loop 0:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.matched_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (a : Array Std.I128 128#usize)
  :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, a1) => keycheck.matched_loop0.body r iter1 a1)
    (iter, a)

/-- [rime_wider::keycheck::matched]: loop body 1:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.matched_loop1.body
  (r : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some l =>
    let i ← params.L + l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r i
    let a2 ← keycheck.add_correlation 32#i128 a1 a
    ok (cont (iter1, a2))

/-- [rime_wider::keycheck::matched]: loop 1:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.matched_loop1
  (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) (a : Array Std.I128 128#usize)
  :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, a1) => keycheck.matched_loop1.body r iter1 a1)
    (iter, a)

/-- [rime_wider::keycheck::matched]: loop body 2:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keycheck.matched_loop2.body
  (a : Array Std.I128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (spread : wide.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide) wide.Wide)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spread)
  | some j =>
    let i ← Array.index_usize a j
    let (m, _) ← wide.magnitude i
    let w ← wide.product m m
    let spread1 ← wide.add spread w
    ok (cont (iter1, spread1))

/-- [rime_wider::keycheck::matched]: loop 2:
    Source: 'rime-wider/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime_wider.keycheck.matched_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize)
  (spread : wide.Wide) :
  Result wide.Wide
  := do
  loop
    (fun (iter1, spread1) => keycheck.matched_loop2.body a iter1 spread1)
    (iter, spread)

/-- [rime_wider::keycheck::matched]:
    Source: 'rime-wider/src/keycheck.rs' -/
def _root_.rime_wider.keycheck.matched
  (row : params.Row) (bound : Std.U64) («over» : Std.U64)
  (r : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result Bool
  := do
  let a := Array.repeat 128#usize 0#i128
  let a1 ← keycheck.matched_loop0 { start := 0#usize, «end» := params.L } r a
  let a2 ← keycheck.matched_loop1 { start := 0#usize, «end» := params.K } r a1
  let i ← share.scale row
  let scaled ← lift (core.convert.num.FromI128I64.from i)
  let b ← lift (UScalar.hcast .I128 bound)
  let i1 ← lift (UScalar.hcast .I128 «over»)
  let i2 ← lift (UScalar.hcast .I128 «over»)
  let unit ← i1 * i2
  let i3 ← 32#i128 * b
  let i4 ← i3 * b
  let i5 ← row.variance - params.RESERVE
  let i6 ← lift (UScalar.hcast .I128 i5)
  let i7 ← i4 * i6
  let i8 ← i7 * scaled
  let most ← i8 * scaled
  let i9 ← unit * params.TAU
  let i10 ← Array.index_usize a2 0#usize
  let i11 ← i9 * i10
  let room ← most - i11
  let a3 := Array.repeat 6#usize 0#u64
  let spread ←
    keycheck.matched_loop2 { start := 1#usize, «end» := 128#usize } a2 a3
  let i12 ← lift (IScalar.hcast .U128 params.FILTER)
  let i13 ← 4#u128 * i12
  let i14 ← unit * unit
  let i15 ← lift (IScalar.hcast .U128 i14)
  let i16 ← i13 * i15
  let spread1 ← wide.times spread i16
  let (size, negative) ← wide.magnitude room
  let w ← wide.product size size
  let fits ← wide.reaches w spread1
  let i17 ← lift (~~~ negative)
  let i18 ← lift (fits &&& i17)
  let i19 ← keycheck.beyond r
  let i20 ← lift (~~~ i19)
  let i21 ← lift (i18 &&& i20)
  let i22 ← core.hint.black_box i21
  ct.open core.core.marker.CopyBool (i22 != 0#u64)

/-- [rime_wider::keycheck::passes]:
    Source: 'rime-wider/src/keycheck.rs' -/
def _root_.rime_wider.keycheck.passes
  (row : params.Row) (r : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result Bool
  := do
  match row.test with
  | params.Test.Matched bound «over» _ _ => keycheck.matched row bound «over» r
  | params.Test.Own _ nom tilt off nb => own.key_check nb nom tilt off r
  | params.Test.None => ok true

end rime_wider
