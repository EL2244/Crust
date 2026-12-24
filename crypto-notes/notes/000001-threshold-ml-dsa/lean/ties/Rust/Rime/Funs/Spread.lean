-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::spread::add_masked]: loop body 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop_body]
def _root_.rime.spread.add_masked_loop.body
  (p : Array Std.I32 256#usize) (mask : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Array.index_usize row i
    let i2 ← Array.index_usize p i
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (i3 &&& mask)
    let i5 ← lift (core.num.I64.wrapping_add i1 i4)
    let a ← Array.update row i i5
    ok (cont (iter1, a))

/-- [rime::spread::add_masked]: loop 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop]
def _root_.rime.spread.add_masked_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.I64 256#usize)
  (p : Array Std.I32 256#usize) (mask : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, row1) => spread.add_masked_loop.body p mask iter1 row1)
    (iter, row)

/-- [rime::spread::add_masked]:
    Source: 'rime/src/spread.rs' -/
@[reducible]
def _root_.rime.spread.add_masked
  (row : Array Std.I64 256#usize) (p : Array Std.I32 256#usize)
  (mask : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  spread.add_masked_loop { start := 0#usize, «end» := 256#usize } row p mask

/-- [rime::spread::add_rows]: loop body 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop_body]
def _root_.rime.spread.add_rows_loop.body
  (c : Array Std.I32 256#usize) (x : Slice (Array Std.I32 256#usize))
  (mask : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (u : Slice (Array Std.I64 256#usize))
  (product : wipe.Wiped (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize)) × (wipe.Wiped (Array Std.I32 256#usize))) (Slice (Array Std.I64
    256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some l =>
    let a ← Slice.index_usize x l
    let a1 ← arith.mul_sparse c a
    let (a2, index_mut_back) ← Slice.index_mut_usize u l
    let a3 ← spread.add_masked a2 a1 mask
    let s := index_mut_back a3
    ok (cont (iter1, s, a1))

/-- [rime::spread::add_rows]: loop 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop]
def _root_.rime.spread.add_rows_loop
  (iter : core.ops.range.Range Std.Usize) (u : Slice (Array Std.I64 256#usize))
  (c : Array Std.I32 256#usize) (x : Slice (Array Std.I32 256#usize))
  (mask : Std.I64) (product : wipe.Wiped (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, u1, product1) => spread.add_rows_loop.body c x mask iter1 u1
      product1)
    (iter, u, product)

/-- [rime::spread::add_rows]:
    Source: 'rime/src/spread.rs' -/
def _root_.rime.spread.add_rows
  (u : Slice (Array Std.I64 256#usize)) (c : Array Std.I32 256#usize)
  (x : Slice (Array Std.I32 256#usize)) (mask : Std.I64) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let a := Array.repeat 256#usize 0#i32
  let product ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) a
  let i := Slice.len x
  spread.add_rows_loop { start := 0#usize, «end» := i } u c x mask product

/-- [rime::spread::{rime::spread::Sums}::add]:
    Source: 'rime/src/spread.rs' -/
def _root_.rime.spread.Sums.add
  (self : spread.Sums) (c : Array Std.I32 256#usize)
  (z : Slice (Array Std.I32 256#usize)) (res : Slice (Array Std.I32 256#usize))
  (take : Std.U8) :
  Result spread.Sums
  := do
  let back ← arith.conj c
  let i ← lift (UScalar.hcast .I64 take)
  let i1 ← lift (core.num.I64.wrapping_sub 0#i64 i)
  let mask ← core.hint.black_box i1
  let v := self.one
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← spread.add_rows s back z mask
  let v1 := self.two
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← spread.add_rows s2 back res mask
  let i2 ← lift (UScalar.cast .U64 take)
  let i3 := self.count
  let i4 ← i3 + i2
  let v2 := deref_mut_back s1
  let v3 := deref_mut_back1 s3
  ok { one := v2, two := v3, count := i4 }

/-- [rime::spread::outside_poly]: loop body 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop_body]
def _root_.rime.spread.outside_poly_loop.body
  (p : Array Std.I32 256#usize) (bound : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (o : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize p i
    let x ← lift (IScalar.cast .I64 i1)
    let i2 ← lift (core.num.I64.wrapping_sub bound x)
    let i3 ← lift (core.num.I64.wrapping_add bound x)
    let i4 ← lift (i2 ||| i3)
    let o2 ← lift (o ||| i4)
    ok (cont (iter1, o2))

/-- [rime::spread::outside_poly]: loop 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop]
def _root_.rime.spread.outside_poly_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (bound : Std.I64) (o : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, o1) => spread.outside_poly_loop.body p bound iter1 o1)
    (iter, o)

/-- [rime::spread::outside_poly]:
    Source: 'rime/src/spread.rs' -/
@[reducible]
def _root_.rime.spread.outside_poly
  (p : Array Std.I32 256#usize) (bound : Std.I64) : Result Std.I64 := do
  spread.outside_poly_loop { start := 0#usize, «end» := 256#usize } p bound
    0#i64

/-- [rime::spread::within]: loop body 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop_body]
def _root_.rime.spread.within_loop.body
  (v : Slice (Array Std.I32 256#usize)) (bound : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (o : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some l =>
    let a ← Slice.index_usize v l
    let i ← spread.outside_poly a bound
    let o2 ← lift (o ||| i)
    ok (cont (iter1, o2))

/-- [rime::spread::within]: loop 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop]
def _root_.rime.spread.within_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (bound : Std.I64) (o : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, o1) => spread.within_loop.body v bound iter1 o1)
    (iter, o)

/-- [rime::spread::within]:
    Source: 'rime/src/spread.rs' -/
def _root_.rime.spread.within
  (v : Slice (Array Std.I32 256#usize)) (bound : Std.I64) : Result Std.U8 := do
  let i := Slice.len v
  let o ← spread.within_loop { start := 0#usize, «end» := i } v bound 0#i64
  let i1 ← core.hint.black_box o
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← i2 >>> 63#i32
  let i4 ← lift (UScalar.cast .U8 i3)
  ok (1#u8 ^^^ i4)

/-- [rime::spread::short]:
    Source: 'rime/src/spread.rs' -/
def _root_.rime.spread.short
  (v : Std.U64) (z : Slice (Array Std.I32 256#usize))
  (res : Slice (Array Std.I32 256#usize)) :
  Result Std.U8
  := do
  let i ← 1058#u64 * v
  let i1 ← arith.isqrt i
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← spread.within z i2
  let i4 ← 529#u64 * v
  let i5 ← i4 / 16#u64
  let i6 ← arith.isqrt i5
  let i7 ← lift (UScalar.hcast .I64 i6)
  let i8 ← i7 + 4096#i64
  let i9 ← spread.within res i8
  ok (i3 &&& i9)

/-- [rime::spread::square_row]: loop body 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop_body]
def _root_.rime.spread.square_row_loop.body
  (row : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize row i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← Array.index_usize row i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let i6 ← lift (IScalar.hcast .U128 i5)
    let s1 ← s + i6
    ok (cont (iter1, s1))

/-- [rime::spread::square_row]: loop 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop]
def _root_.rime.spread.square_row_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.I64 256#usize)
  (s : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, s1) => spread.square_row_loop.body row iter1 s1)
    (iter, s)

/-- [rime::spread::square_row]:
    Source: 'rime/src/spread.rs' -/
@[reducible]
def _root_.rime.spread.square_row (row : Array Std.I64 256#usize) : Result Std.U128 := do
  spread.square_row_loop { start := 0#usize, «end» := 256#usize } row 0#u128

/-- [rime::spread::square]: loop body 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop_body]
def _root_.rime.spread.square_loop.body
  (u : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (s : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let a ← Slice.index_usize u l
    let i ← spread.square_row a
    let s1 ← s + i
    ok (cont (iter1, s1))

/-- [rime::spread::square]: loop 0:
    Source: 'rime/src/spread.rs' -/
@[rust_loop]
def _root_.rime.spread.square_loop
  (iter : core.ops.range.Range Std.Usize) (u : Slice (Array Std.I64 256#usize))
  (s : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, s1) => spread.square_loop.body u iter1 s1)
    (iter, s)

/-- [rime::spread::square]:
    Source: 'rime/src/spread.rs' -/
def _root_.rime.spread.square (u : Slice (Array Std.I64 256#usize)) : Result Std.U128 := do
  let i := Slice.len u
  spread.square_loop { start := 0#usize, «end» := i } u 0#u128

/-- [rime::spread::{rime::spread::Sums}::holds]:
    Source: 'rime/src/spread.rs' -/
def _root_.rime.spread.Sums.holds
  (self : spread.Sums) (level : params.Level) (v : Std.U64) : Result Bool := do
  let i := self.count
  let count ← lift (UScalar.cast .U128 i)
  let v1 ← lift (UScalar.cast .U128 v)
  let i1 ← 6#usize * 256#usize
  let i2 ← i1 * level.tau
  let i3 ← i2 * level.l
  let i4 ← core.num.Usize.div_ceil i3 5#usize
  let one ← lift (UScalar.cast .U128 i4)
  let i5 ← 6#usize * 256#usize
  let i6 ← i5 * level.tau
  let i7 ← i6 * level.k
  let i8 ← core.num.Usize.div_ceil i7 5#usize
  let two ← lift (UScalar.cast .U128 i8)
  let v2 := self.one
  let s := alloc.vec.Vec.deref v2
  let i9 ← spread.square s
  let i10 ← one * count
  let i11 ← i10 * 32#u128
  let i12 ← i11 * v1
  let v3 := self.two
  let s1 := alloc.vec.Vec.deref v3
  let i13 ← spread.square s1
  let i14 ← two * count
  let i15 ← v1 + 5592406#u128
  let i16 ← i14 * i15
  ok ((i9 <= i12) && (i13 <= i16))

/-- [rime::spread::{rime::spread::Sums}::new]:
    Source: 'rime/src/spread.rs' -/
def _root_.rime.spread.Sums.new (level : params.Level) : Result spread.Sums := do
  let a := Array.repeat 256#usize 0#i64
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      level.l
  let one ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i64
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 level.k
  let two ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v1
  let w ←
    wipe.Wiped.new (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
      0#u64
  ok { one, two, count := w }

end rime
