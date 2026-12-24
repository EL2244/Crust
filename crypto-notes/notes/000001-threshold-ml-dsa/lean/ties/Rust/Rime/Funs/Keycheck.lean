-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::keycheck::normalise]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.normalise_loop.body
  (unit : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (g : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some m =>
    let i ← Array.index_usize g m
    let i1 ← lift (IScalar.cast .I128 i)
    let i2 ← i1 * unit
    let i3 ← i2 >>> 48#i32
    let i4 ← lift (IScalar.cast .I64 i3)
    let a ← Array.update g m i4
    ok (cont (iter1, a))

/-- [rime::keycheck::normalise]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.normalise_loop
  (iter : core.ops.range.Range Std.Usize) (g : Array Std.I64 128#usize)
  (unit : Std.I128) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, g1) => keycheck.normalise_loop.body unit iter1 g1)
    (iter, g)

/-- [rime::keycheck::normalise]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.normalise
  (g : Array Std.I64 128#usize) (nom : Std.U64) :
  Result (Array Std.I64 128#usize)
  := do
  let i ← 1#i128 <<< 88#i32
  let i1 ← lift (UScalar.hcast .I128 nom)
  let unit ← i / i1
  keycheck.normalise_loop { start := 0#usize, «end» := 128#usize } g unit

/-- [rime::keycheck::correlation]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.correlation_loop.body
  (ext1 : Array Std.I32 512#usize) (shifted : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize ext1 i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Slice.index_usize shifted i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let s1 ← lift (core.num.I64.wrapping_add s i5)
    ok (cont (iter1, s1))

/-- [rime::keycheck::correlation]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.correlation_loop
  (iter : core.ops.range.Range Std.Usize) (ext1 : Array Std.I32 512#usize)
  (shifted : Slice Std.I32) (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => keycheck.correlation_loop.body ext1 shifted iter1 s1)
    (iter, s)

/-- [rime::keycheck::correlation]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.correlation
  (ext1 : Array Std.I32 512#usize) (j : Std.Usize) : Result Std.I64 := do
  let i ← j + 256#usize
  let shifted ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) ext1
      { start := j, «end» := i }
  keycheck.correlation_loop { start := 0#usize, «end» := 256#usize } ext1
    shifted 0#i64

/-- [rime::keycheck::gather]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.gather_loop.body
  (ext1 : Array Std.I32 512#usize) (weight : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (g : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some m =>
    let i ← keycheck.correlation ext1 m
    let i1 ← weight * i
    let i2 ← Array.index_usize g m
    let i3 ← i2 + i1
    let a ← Array.update g m i3
    ok (cont (iter1, a))

/-- [rime::keycheck::gather]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.gather_loop
  (iter : core.ops.range.Range Std.Usize) (ext1 : Array Std.I32 512#usize)
  (weight : Std.I64) (g : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, g1) => keycheck.gather_loop.body ext1 weight iter1 g1)
    (iter, g)

/-- [rime::keycheck::gather]:
    Source: 'rime/src/keycheck.rs' -/
@[reducible]
def _root_.rime.keycheck.gather
  (ext1 : Array Std.I32 512#usize) (weight : Std.I64)
  (g : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  keycheck.gather_loop { start := 0#usize, «end» := 128#usize } ext1 weight g

/-- [rime::keycheck::extend]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.extend_loop.body
  (p : Array Std.I32 256#usize) (top : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (ext1 : Array Std.I32 512#usize)
  (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    512#usize) × Std.I64) (Std.I64 × (Array Std.I32 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ext1))
  | some i =>
    let i1 ← Array.index_usize p i
    let x ← lift (IScalar.cast .I64 i1)
    let i2 ← x + top
    let i3 ← top - 1#i64
    let i4 ← i3 - x
    let i5 ← lift (i2 ||| i4)
    let out1 ← lift (out ||| i5)
    let i6 ← -. top
    let i7 ← arith.clamp x i6 top
    let v ← lift (IScalar.cast .I32 i7)
    let ext2 ← Array.update ext1 i v
    let i8 ← 256#usize + i
    let i9 ← -. v
    let a ← Array.update ext2 i8 i9
    ok (cont (iter1, a, out1))

/-- [rime::keycheck::extend]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.extend_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (top : Std.I64) (ext1 : Array Std.I32 512#usize) (out : Std.I64) :
  Result (Std.I64 × (Array Std.I32 512#usize))
  := do
  loop
    (fun (iter1, ext2, out1) => keycheck.extend_loop.body p top iter1 ext2
      out1)
    (iter, ext1, out)

/-- [rime::keycheck::extend]:
    Source: 'rime/src/keycheck.rs' -/
@[reducible]
def _root_.rime.keycheck.extend
  (p : Array Std.I32 256#usize) (top : Std.I64)
  (ext1 : Array Std.I32 512#usize) :
  Result (Std.I64 × (Array Std.I32 512#usize))
  := do
  keycheck.extend_loop { start := 0#usize, «end» := 256#usize } p top ext1
    0#i64

/-- [rime::keycheck::gram]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.gram_loop.body
  (v : Slice (Array Std.I32 256#usize)) (top : Std.I64) (weight : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (g : Array Std.I64 128#usize)
  (ext1 : Array Std.I32 512#usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize) × (Array Std.I32 512#usize) × Std.I64) ((Array Std.I64
    128#usize) × (Array Std.I32 512#usize) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, ext1, out))
  | some l =>
    let a ← Slice.index_usize v l
    let (i, ext2) ← keycheck.extend a top ext1
    let out1 ← lift (out ||| i)
    let g1 ← keycheck.gather ext2 weight g
    ok (cont (iter1, g1, ext2, out1))

/-- [rime::keycheck::gram]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.gram_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (top : Std.I64) (weight : Std.I64) (g : Array Std.I64 128#usize)
  (ext1 : Array Std.I32 512#usize) (out : Std.I64) :
  Result ((Array Std.I64 128#usize) × (Array Std.I32 512#usize) × Std.I64)
  := do
  loop
    (fun (iter1, g1, ext2, out1) => keycheck.gram_loop.body v top weight iter1
      g1 ext2 out1)
    (iter, g, ext1, out)

/-- [rime::keycheck::gram]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.gram
  (v : Slice (Array Std.I32 256#usize)) (top : Std.I64) (weight : Std.I64)
  (g : Array Std.I64 128#usize) :
  Result (Std.I64 × (Array Std.I64 128#usize))
  := do
  let ext1 := Array.repeat 512#usize 0#i32
  let i := Slice.len v
  let (g1, ext2, out) ←
    keycheck.gram_loop { start := 0#usize, «end» := i } v top weight g ext1
      0#i64
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) ext2
  ok (out, g1)

/-- [rime::keycheck::autocorrelation]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.autocorrelation
  (nb : Std.U32) (nom : Std.U64) (share1 : arith.Pair)
  (g : Array Std.I64 128#usize) :
  Result (Std.I64 × (Array Std.I64 128#usize))
  := do
  let top ← 1#i64 <<< nb
  let s := alloc.vec.Vec.deref share1.one
  let (out, g1) ← keycheck.gram s top 1#i64 g
  let s1 := alloc.vec.Vec.deref share1.two
  let (i, g2) ← keycheck.gram s1 top 2#i64 g1
  let out1 ← lift (out ||| i)
  let g3 ← keycheck.normalise g2 nom
  ok (out1, g3)

/-- [rime::keycheck::rest]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.rest_loop.body
  (lam : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (un : Array Std.I64 128#usize) (s : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize) × Std.I128) (Std.I128 × (Array Std.I64 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, un))
  | some m =>
    let i ← Array.index_usize un m
    let i1 ← lift (IScalar.cast .I128 i)
    let i2 ← Array.index_usize un m
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← i1 * i3
    let s1 ← s + i4
    let i5 ← Array.index_usize un m
    let i6 ← lam * i5
    let i7 ← i6 >>> 10#i32
    let a ← Array.update un m i7
    ok (cont (iter1, a, s1))

/-- [rime::keycheck::rest]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.rest_loop
  (iter : core.ops.range.Range Std.Usize) (un : Array Std.I64 128#usize)
  (lam : Std.I64) (s : Std.I128) :
  Result (Std.I128 × (Array Std.I64 128#usize))
  := do
  loop
    (fun (iter1, un1, s1) => keycheck.rest_loop.body lam iter1 un1 s1)
    (iter, un, s)

/-- [rime::keycheck::rest]:
    Source: 'rime/src/keycheck.rs' -/
@[reducible]
def _root_.rime.keycheck.rest
  (un : Array Std.I64 128#usize) (lam : Std.I64) :
  Result (Std.I128 × (Array Std.I64 128#usize))
  := do
  keycheck.rest_loop { start := 1#usize, «end» := 128#usize } un lam 0#i128

/-- [rime::keycheck::worst_case_check]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.worst_case_check
  (level : params.Level) (nb : Std.U32) (nom : Std.U64) (off : Std.I64)
  (filter : Std.I64) (share1 : arith.Pair) :
  Result Bool
  := do
  let g := Array.repeat 128#usize 0#i64
  let (out, g1) ← keycheck.autocorrelation nb nom share1 g
  let i ← off <<< 10#i32
  let i1 ← lift (UScalar.hcast .I64 level.tau)
  let i2 ← Array.index_usize g1 0#usize
  let i3 ← i1 * i2
  let i4 ← i3 >>> 10#i32
  let i5 ← i4 + 1#i64
  let room ← i - i5
  let (spread1, g2) ← keycheck.rest g1 0#i64
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) g2
  let i6 ← lift (IScalar.cast .I128 filter)
  let i7 ← 4#i128 * i6
  let i8 ← i7 * spread1
  let i9 ← i8 >>> 20#i32
  let i10 ← lift (IScalar.cast .I128 room)
  let i11 ← lift (IScalar.cast .I128 room)
  let i12 ← i10 * i11
  ok (((out >= 0#i64) && (room > 0#i64)) && (i9 < i12))

/-- [rime::keycheck::over_255]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.over_255 (x : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← i * 9259542123273814145#u128
  let i2 ← i1 >>> 71#i32
  ok (UScalar.cast .U64 i2)

/-- [rime::keycheck::grow]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.grow_loop.body
  (ext1 : Array Std.I32 512#usize) (sc : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some m =>
    let i ← Array.index_usize ext1 m
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← keycheck.correlation ext1 m
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← sc * i3
    let i5 ← i4 >>> 60#i32
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← i1 + i6
    let a1 ← Array.update a m i7
    ok (cont (iter1, a1))

/-- [rime::keycheck::grow]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.grow_loop
  (iter : core.ops.range.Range Std.Usize) (ext1 : Array Std.I32 512#usize)
  (sc : Std.I128) (a : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, a1) => keycheck.grow_loop.body ext1 sc iter1 a1)
    (iter, a)

/-- [rime::keycheck::grow]:
    Source: 'rime/src/keycheck.rs' -/
@[reducible]
def _root_.rime.keycheck.grow
  (ext1 : Array Std.I32 512#usize) (sc : Std.I128)
  (a : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  keycheck.grow_loop { start := 1#usize, «end» := 128#usize } ext1 sc a

/-- [rime::keycheck::excess]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.excess_loop.body
  (ext1 : Array Std.I32 512#usize) (cut : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some m =>
    let i ← Array.index_usize ext1 m
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← arith.magnitude i1
    let i3 ← 2#i64 * i2
    let i4 ← i3 - cut
    let i5 ← arith.positive i4
    let s1 ← s + i5
    ok (cont (iter1, s1))

/-- [rime::keycheck::excess]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.excess_loop
  (iter : core.ops.range.Range Std.Usize) (ext1 : Array Std.I32 512#usize)
  (cut : Std.I64) (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => keycheck.excess_loop.body ext1 cut iter1 s1)
    (iter, s)

/-- [rime::keycheck::excess]:
    Source: 'rime/src/keycheck.rs' -/
@[reducible]
def _root_.rime.keycheck.excess
  (ext1 : Array Std.I32 512#usize) (cut : Std.I64) : Result Std.I64 := do
  keycheck.excess_loop { start := 1#usize, «end» := 128#usize } ext1 cut 0#i64

/-- [rime::keycheck::LIMIT]
    Source: 'rime/src/keycheck.rs' -/
@[global_simps, irreducible]
def _root_.rime.keycheck.LIMIT : Result Std.I64 := 1#i64 <<< 27#i32

/-- [rime::keycheck::mirror]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.mirror_loop.body
  (a : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (ext1 : Array Std.I32 512#usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    512#usize) × Std.I64) (Std.I64 × (Array Std.I32 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ext1))
  | some m =>
    let i ← Array.index_usize a m
    let i1 ← arith.magnitude i
    let i2 ← keycheck.LIMIT
    let i3 ← i2 - i1
    let out1 ← lift (out ||| i3)
    let i4 ← Array.index_usize a m
    let i5 ← keycheck.LIMIT
    let i6 ← -. i5
    let i7 ← keycheck.LIMIT
    let i8 ← arith.clamp i4 i6 i7
    let v ← lift (IScalar.cast .I32 i8)
    let ext2 ← Array.update ext1 m v
    let i9 ← 256#usize - m
    let i10 ← -. v
    let ext3 ← Array.update ext2 i9 i10
    let i11 ← 256#usize + m
    let i12 ← -. v
    let ext4 ← Array.update ext3 i11 i12
    let i13 ← 512#usize - m
    let a1 ← Array.update ext4 i13 v
    ok (cont (iter1, a1, out1))

/-- [rime::keycheck::mirror]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.mirror_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 128#usize)
  (ext1 : Array Std.I32 512#usize) (out : Std.I64) :
  Result (Std.I64 × (Array Std.I32 512#usize))
  := do
  loop
    (fun (iter1, ext2, out1) => keycheck.mirror_loop.body a iter1 ext2 out1)
    (iter, ext1, out)

/-- [rime::keycheck::mirror]:
    Source: 'rime/src/keycheck.rs' -/
@[reducible]
def _root_.rime.keycheck.mirror
  (a : Array Std.I64 128#usize) (ext1 : Array Std.I32 512#usize) :
  Result (Std.I64 × (Array Std.I32 512#usize))
  := do
  keycheck.mirror_loop { start := 1#usize, «end» := 128#usize } a ext1 0#i64

/-- [rime::keycheck::ONE]
    Source: 'rime/src/keycheck.rs' -/
@[global_simps, irreducible]
def _root_.rime.keycheck.ONE : Result Std.I64 := 1#i64 <<< 30#i32

/-- [rime::keycheck::psi]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.psi_loop.body
  (x : Std.I128) (iter : core.ops.range.Range Std.U32) (p : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done p)
  | some step =>
    let i ← lift (UScalar.hcast .I128 step)
    let j ← 24#i128 - i
    let i1 ← keycheck.ONE
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← x * p
    let i4 ← i3 >>> 30#i32
    let i5 ← i4 + 1#i128
    let i6 ← 1#i128 <<< 40#i32
    let i7 ← 2#i128 * j
    let i8 ← i7 + 1#i128
    let i9 ← 2#i128 * j
    let i10 ← i9 + 2#i128
    let i11 ← i8 * i10
    let i12 ← i6 / i11
    let i13 ← i12 + 1#i128
    let i14 ← i5 * i13
    let i15 ← i14 >>> 40#i32
    let i16 ← i2 + i15
    let p1 ← i16 + 1#i128
    ok (cont (iter1, p1))

/-- [rime::keycheck::psi]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.psi_loop
  (iter : core.ops.range.Range Std.U32) (x : Std.I128) (p : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, p1) => keycheck.psi_loop.body x iter1 p1)
    (iter, p)

/-- [rime::keycheck::psi]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.psi (u : Std.I64) : Result Std.I128 := do
  let i ← lift (IScalar.cast .I128 u)
  let i1 ← lift (IScalar.cast .I128 u)
  let i2 ← i * i1
  let i3 ← i2 >>> 30#i32
  let x ← i3 + 1#i128
  let i4 ← keycheck.ONE
  let i5 ← lift (IScalar.cast .I128 i4)
  let p ← 2#i128 * i5
  keycheck.psi_loop { start := 0#u32, «end» := 24#u32 } x p

/-- [rime::keycheck::CUT]
    Source: 'rime/src/keycheck.rs' -/
@[global_simps, irreducible]
def _root_.rime.keycheck.CUT : Array Std.I64 59#usize :=
  Array.make 59#usize [
    738#i64, 681#i64, 645#i64, 619#i64, 597#i64, 580#i64, 564#i64, 551#i64,
    539#i64, 528#i64, 518#i64, 508#i64, 500#i64, 491#i64, 484#i64, 476#i64,
    469#i64, 463#i64, 457#i64, 451#i64, 445#i64, 439#i64, 434#i64, 429#i64,
    424#i64, 419#i64, 414#i64, 409#i64, 405#i64, 401#i64, 396#i64, 392#i64,
    388#i64, 384#i64, 380#i64, 377#i64, 373#i64, 369#i64, 366#i64, 362#i64,
    359#i64, 356#i64, 352#i64, 349#i64, 346#i64, 343#i64, 340#i64, 337#i64,
    334#i64, 331#i64, 328#i64, 325#i64, 322#i64, 320#i64, 317#i64, 314#i64,
    312#i64, 309#i64, 306#i64
    ]

/-- [rime::keycheck::mgf_step]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.mgf_step
  (a : Array Std.I64 128#usize) (ext1 : Array Std.I32 512#usize)
  (k : Std.Usize) :
  Result ((Std.I64 × Std.I64) × (Array Std.I64 128#usize) × (Array Std.I32
    512#usize))
  := do
  let (out, ext2) ← keycheck.mirror a ext1
  let energy ← keycheck.correlation ext2 0#usize
  let i ← lift (IScalar.hcast .U64 energy)
  let i1 ← keycheck.over_255 i
  let i2 ← arith.isqrt i1
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← 2#i64 * i3
  let i5 ← k - 2#usize
  let i6 ← Array.index_usize keycheck.CUT i5
  let i7 ← i4 * i6
  let cut ← i7 >>> 8#i32
  let i8 ← lift (UScalar.hcast .I64 k)
  let i9 ← i8 - 1#i64
  let i10 ← i9 * cut
  let i11 ← keycheck.excess ext2 cut
  let i12 ← 2#i64 * i11
  let u ← i10 + i12
  let i13 ← keycheck.ONE
  let i14 ← 8#i64 * i13
  let i15 ← arith.least u i14
  let i16 ← keycheck.psi i15
  let i17 ← 2#i128 * i16
  let i18 ← 1#i128 <<< 40#i32
  let i19 ← lift (UScalar.hcast .I128 k)
  let i20 ← 257#i128 - i19
  let i21 ← i18 / i20
  let i22 ← i21 + 1#i128
  let i23 ← i17 * i22
  let i24 ← i23 >>> 40#i32
  let sc ← i24 + 1#i128
  let a1 ← keycheck.grow ext2 sc a
  let i25 ← lift (UScalar.hcast .I64 k)
  let i26 ← i25 - 1#i64
  let i27 ← lift (IScalar.cast .I128 energy)
  let i28 ← sc * i27
  let i29 ← i28 >>> 60#i32
  let i30 ← lift (IScalar.cast .I64 i29)
  let i31 ← i30 + 1#i64
  let i32 ← i26 * i31
  let i33 ← keycheck.ONE
  let i34 ← 8#i64 * i33
  let i35 ← i34 - u
  let i36 ← lift (out ||| i35)
  ok ((i32, i36), a1, ext2)

/-- [rime::keycheck::log_mgf]: loop body 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.rime.keycheck.log_mgf_loop.body
  (tau : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I64 128#usize) (ext1 : Array Std.I32 512#usize)
  (bound : Std.I64) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize) × (Array Std.I32 512#usize) × Std.I64 × Std.I64) ((Array Std.I64
    128#usize) × (Array Std.I32 512#usize) × Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, ext1, bound, out))
  | some step =>
    let i ← tau - step
    let ((term, flag), a1, ext2) ← keycheck.mgf_step a ext1 i
    let bound1 ← bound + term
    let out1 ← lift (out ||| flag)
    ok (cont (iter1, a1, ext2, bound1, out1))

/-- [rime::keycheck::log_mgf]: loop 0:
    Source: 'rime/src/keycheck.rs' -/
@[rust_loop]
def _root_.rime.keycheck.log_mgf_loop
  (iter : core.ops.range.Range Std.Usize) (tau : Std.Usize)
  (a : Array Std.I64 128#usize) (ext1 : Array Std.I32 512#usize)
  (bound : Std.I64) (out : Std.I64) :
  Result ((Array Std.I64 128#usize) × (Array Std.I32 512#usize) × Std.I64 ×
    Std.I64)
  := do
  loop
    (fun (iter1, a1, ext2, bound1, out1) => keycheck.log_mgf_loop.body tau
      iter1 a1 ext2 bound1 out1)
    (iter, a, ext1, bound, out)

/-- [rime::keycheck::log_mgf]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.log_mgf
  (tau : Std.Usize) (a : Array Std.I64 128#usize) :
  Result ((Std.I64 × Bool) × (Array Std.I64 128#usize))
  := do
  let ext1 := Array.repeat 512#usize 0#i32
  let i ← tau - 1#usize
  let (a1, ext2, bound, out) ←
    keycheck.log_mgf_loop { start := 0#usize, «end» := i } tau a ext1 0#i64
      0#i64
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) ext2
  ok ((bound, out >= 0#i64), a1)

/-- [rime::keycheck::key_check]:
    Source: 'rime/src/keycheck.rs' -/
def _root_.rime.keycheck.key_check
  (level : params.Level) (nb : Std.U32) (nom : Std.U64) (lam : Std.I64)
  (off : Std.I64) (share1 : arith.Pair) :
  Result Bool
  := do
  let g := Array.repeat 128#usize 0#i64
  let (out, g1) ← keycheck.autocorrelation nb nom share1 g
  let i ← lift (UScalar.hcast .I64 level.tau)
  let i1 ← Array.index_usize g1 0#usize
  let i2 ← i * i1
  let i3 ← i2 >>> 10#i32
  let mean ← i3 + 1#i64
  let i4 ← keycheck.ONE
  let i5 ← level.cap * i4
  let i6 ← i5 - mean
  let room ← lift (IScalar.cast .I128 i6)
  let (spread1, g2) ← keycheck.rest g1 lam
  let ((bound, fine), g3) ← keycheck.log_mgf level.tau g2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) g3
  let i7 ← lam * mean
  let i8 ← off + i7
  let i9 ← i8 + bound
  let i10 ← 2#i128 * level.spread
  let i11 ← i10 * spread1
  let i12 ← i11 >>> 20#i32
  let i13 ← room * room
  ok ((((out >= 0#i64) && fine) && (i9 <= 0#i64)) && (i12 < i13))

end rime
