-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::accept::PAD_DRAW]
    Source: 'all-live/src/accept.rs' -/
@[global_simps, irreducible]
def _root_.all_live.accept.PAD_DRAW : Result Std.U64 := 1#u64 <<< 31#i32

/-- [all_live::accept::PAD_VARIANCE]
    Source: 'all-live/src/accept.rs' -/
@[global_simps, irreducible]
def _root_.all_live.accept.PAD_VARIANCE : Result Std.U128 := do
  let i ← 1#u128 <<< 31#i32
  let i1 ← 1#u128 <<< 59#i32
  let i2 ← i + i1
  let i3 ← 1#u128 <<< 87#i32
  i2 + i3

/-- [all_live::accept::LOW]
    Source: 'all-live/src/accept.rs' -/
@[global_simps, irreducible]
def _root_.all_live.accept.LOW : Result Std.U128 := do let i ← 1#u128 <<< 64#i32
                                                       i - 1#u128

/-- [all_live::accept::{impl core::clone::Clone for all_live::accept::Wide}::clone]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.Wide.Insts.CoreCloneClone.clone
  (self : accept.Wide) : Result accept.Wide := do
  ok self

/-- Trait implementation: [all_live::accept::{impl core::clone::Clone for all_live::accept::Wide}]
    Source: 'all-live/src/accept.rs' -/
@[reducible]
def _root_.all_live.accept.Wide.Insts.CoreCloneClone : core.clone.Clone accept.Wide := {
  clone := accept.Wide.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [all_live::accept::{impl core::marker::Copy for all_live::accept::Wide}]
    Source: 'all-live/src/accept.rs' -/
@[reducible]
def _root_.all_live.accept.Wide.Insts.CoreMarkerCopy : core.marker.Copy accept.Wide := {
  cloneInst := accept.Wide.Insts.CoreCloneClone
}

/-- [all_live::accept::product]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.product (a : Std.U128) (b : Std.U128) : Result accept.Wide := do
  let i ← accept.LOW
  let i1 ← lift (a &&& i)
  let i2 ← accept.LOW
  let i3 ← lift (b &&& i2)
  let low ← lift (core.num.U128.wrapping_mul i1 i3)
  let i4 ← accept.LOW
  let i5 ← lift (a &&& i4)
  let i6 ← b >>> 64#i32
  let left ← lift (core.num.U128.wrapping_mul i5 i6)
  let i7 ← a >>> 64#i32
  let i8 ← accept.LOW
  let i9 ← lift (b &&& i8)
  let right ← lift (core.num.U128.wrapping_mul i7 i9)
  let i10 ← a >>> 64#i32
  let i11 ← b >>> 64#i32
  let top ← lift (core.num.U128.wrapping_mul i10 i11)
  let i12 ← low >>> 64#i32
  let i13 ← accept.LOW
  let i14 ← lift (left &&& i13)
  let i15 ← lift (core.num.U128.wrapping_add i12 i14)
  let i16 ← accept.LOW
  let i17 ← lift (right &&& i16)
  let middle ← lift (core.num.U128.wrapping_add i15 i17)
  let i18 ← left >>> 64#i32
  let i19 ← lift (core.num.U128.wrapping_add top i18)
  let i20 ← right >>> 64#i32
  let i21 ← lift (core.num.U128.wrapping_add i19 i20)
  let i22 ← middle >>> 64#i32
  let high ← lift (core.num.U128.wrapping_add i21 i22)
  let i23 ← accept.LOW
  let i24 ← lift (low &&& i23)
  let i25 ← middle <<< 64#i32
  let i26 ← lift (i24 ||| i25)
  ok { low := i26, high }

/-- [all_live::accept::less]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.less
  (a : Std.U128) (b : Std.U128) : Result (Std.U128 × Std.U128) := do
  let d ← lift (core.num.U128.wrapping_sub a b)
  let i ← lift (~~~ a)
  let i1 ← lift (i &&& b)
  let i2 ← lift (a ^^^ b)
  let i3 ← lift (~~~ i2)
  let i4 ← lift (i3 &&& d)
  let i5 ← lift (i1 ||| i4)
  let i6 ← i5 >>> 127#i32
  ok (d, i6)

/-- [all_live::accept::reaches]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.reaches (a : accept.Wide) (b : accept.Wide) : Result Std.U64 := do
  let (_, borrow) ← accept.less a.low b.low
  let i ← lift (core.num.U128.wrapping_sub a.high b.high)
  let i1 ← lift (core.num.U128.wrapping_sub i borrow)
  let sign ← i1 >>> 127#i32
  let i2 ← lift (UScalar.cast .U64 sign)
  ok (core.num.U64.wrapping_sub i2 1#u64)

/-- [all_live::accept::negative]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.negative (x : Std.I64) : Result Std.U64 := do
  let i ← x >>> 63#i32
  let i1 ← lift (IScalar.hcast .U64 i)
  core.hint.black_box i1

/-- [all_live::accept::square]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.square (x : Std.I64) : Result Std.U128 := do
  let sign ← accept.negative x
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← lift (i ^^^ sign)
  let i2 ← lift (core.num.U64.wrapping_sub i1 sign)
  let size ← lift (UScalar.cast .U128 i2)
  ok (core.num.U128.wrapping_mul size size)

/-- [all_live::accept::dot]: loop body 0:
    Source: 'all-live/src/accept.rs' -/
@[rust_loop_body]
def _root_.all_live.accept.dot_loop.body
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Array.index_usize b i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let s1 ← lift (core.num.I64.wrapping_add s i5)
    ok (cont (iter1, s1))

/-- [all_live::accept::dot]: loop 0:
    Source: 'all-live/src/accept.rs' -/
@[rust_loop]
def _root_.all_live.accept.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (b : Array Std.I32 256#usize) (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => accept.dot_loop.body a b iter1 s1)
    (iter, s)

/-- [all_live::accept::dot]:
    Source: 'all-live/src/accept.rs' -/
@[reducible]
def _root_.all_live.accept.dot
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize) :
  Result Std.I64
  := do
  accept.dot_loop { start := 0#usize, «end» := 256#usize } a b 0#i64

/-- [all_live::accept::dots]: loop body 0:
    Source: 'all-live/src/accept.rs' -/
@[rust_loop_body]
def _root_.all_live.accept.dots_loop.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let a1 ← Slice.index_usize a l
    let a2 ← Slice.index_usize b l
    let i ← accept.dot a1 a2
    let s1 ← lift (core.num.I64.wrapping_add s i)
    ok (cont (iter1, s1))

/-- [all_live::accept::dots]: loop 0:
    Source: 'all-live/src/accept.rs' -/
@[rust_loop]
def _root_.all_live.accept.dots_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => accept.dots_loop.body a b iter1 s1)
    (iter, s)

/-- [all_live::accept::dots]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.dots
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result Std.I64
  := do
  let i := Slice.len a
  accept.dots_loop { start := 0#usize, «end» := i } a b 0#i64

/-- [all_live::accept::weighed]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.weighed (a : piece.Pair) (b : piece.Pair) : Result Std.I64 := do
  let s := alloc.vec.Vec.deref a.one
  let s1 := alloc.vec.Vec.deref b.one
  let i ← accept.dots s s1
  let s2 := alloc.vec.Vec.deref a.two
  let s3 := alloc.vec.Vec.deref b.two
  let i1 ← accept.dots s2 s3
  let i2 ← lift (core.num.I64.wrapping_mul i1 32#i64)
  ok (core.num.I64.wrapping_add i i2)

/-- [all_live::accept::pad]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.pad (a : Std.I32) (b : Std.I32) (c : Std.I32) : Result Std.I64 := do
  let i ← lift (IScalar.cast .I64 a)
  let i1 ← lift (IScalar.cast .I64 b)
  let i2 ← i1 <<< 14#i32
  let i3 ← lift (core.num.I64.wrapping_add i i2)
  let i4 ← lift (IScalar.cast .I64 c)
  let i5 ← i4 <<< 28#i32
  ok (core.num.I64.wrapping_add i3 i5)

/-- [all_live::accept::entry]: loop body 0:
    Source: 'all-live/src/accept.rs' -/
@[rust_loop_body]
def _root_.all_live.accept.entry_loop.body
  (v : alloc.vec.Vec Std.U64) (z : Std.I64) (b : Std.I64) (down : Std.U64)
  (low : Std.U128) (i : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (gap : Std.I64) (found : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.U64)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let i1 ← accept.square gap
    let i2 ← accept.PAD_VARIANCE
    let w ← accept.product i2 i1
    let «over» ← accept.reaches { low, high := i } w
    let under ← accept.negative gap
    let i3 ← lift (~~~ down)
    let i4 ← lift (under ||| «over»)
    let i5 ← lift (i3 &&& i4)
    let i6 ← lift (down &&& under)
    let i7 ← lift (~~~ «over»)
    let i8 ← lift (i6 &&& i7)
    let i9 ← lift (i5 ||| i8)
    let passed ← core.hint.black_box i9
    let i10 ← j + 1#usize
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i10
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v j
    let i13 ← lift (core.num.U64.wrapping_sub i11 i12)
    let i14 ← lift (passed &&& i13)
    let found1 ← lift (core.num.U64.wrapping_add found i14)
    let i15 ← b * z
    let gap1 ← lift (core.num.I64.wrapping_add gap i15)
    ok (cont (iter1, gap1, found1))

/-- [all_live::accept::entry]: loop 0:
    Source: 'all-live/src/accept.rs' -/
@[rust_loop]
def _root_.all_live.accept.entry_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (z : Std.I64) (b : Std.I64) (down : Std.U64) (low : Std.U128) (i : Std.U128)
  (gap : Std.I64) (found : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, gap1, found1) => accept.entry_loop.body v z b down low i iter1
      gap1 found1)
    (iter, gap, found)

/-- [all_live::accept::entry]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.entry
  (row : params.Row) (p : Std.I64) (s : Std.I64) (pad : Std.I64) :
  Result Std.U64
  := do
  let i ← lift (UScalar.hcast .I64 row.variance)
  let z ← 32#i64 * i
  let b ← lift (UScalar.hcast .I64 row.bound)
  let m ← lift (UScalar.hcast .I64 row.cells)
  let i1 ← b * b
  let i2 ← i1 * z
  let i3 ← params.DENOMINATOR * params.DENOMINATOR
  let i4 ← lift (core.num.I64.wrapping_mul i3 s)
  let room ← lift (core.num.I64.wrapping_sub i2 i4)
  let i5 ← lift (IScalar.hcast .U64 room)
  let i6 ← accept.negative room
  let i7 ← lift (~~~ i6)
  let i8 ← lift (i5 &&& i7)
  let room1 ← lift (UScalar.cast .U128 i8)
  let i9 ← accept.square pad
  let i10 ← z * m
  let i11 ← i10 * m
  let i12 ← lift (IScalar.hcast .U128 i11)
  let i13 ← lift (core.num.U128.wrapping_mul room1 i12)
  let size ← accept.product i9 i13
  let down ← accept.negative pad
  let i14 ← lift (down &&& 1#u64)
  let i15 ← lift (UScalar.cast .U128 i14)
  let (low, borrow) ← accept.less size.low i15
  let i16 ← lift (core.num.U128.wrapping_sub size.high borrow)
  let i17 ← (-10)#i64 * m
  let i18 ← i17 * b
  let i19 ← i18 * z
  let i20 ← m * params.DENOMINATOR
  let i21 ← lift (core.num.I64.wrapping_mul i20 p)
  let gap ← lift (core.num.I64.wrapping_sub i19 i21)
  let found ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      row.table 0#usize
  let i22 := alloc.vec.Vec.len row.table
  let i23 ← i22 - 1#usize
  accept.entry_loop { start := 0#usize, «end» := i23 } row.table z b down low
    i16 gap found

/-- [all_live::accept::accept]:
    Source: 'all-live/src/accept.rs' -/
def _root_.all_live.accept.accept (entry : Std.U64) (coin : Std.U64) : Result Std.U8 := do
  let i ← coin >>> 1#i32
  let i1 ← lift (core.num.U64.wrapping_sub i entry)
  let i2 ← i1 >>> 63#i32
  ok (UScalar.cast .U8 i2)

end all_live
