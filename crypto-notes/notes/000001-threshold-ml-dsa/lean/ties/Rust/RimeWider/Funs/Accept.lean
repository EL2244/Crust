-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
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

/-- [rime_wider::accept::PAD_DRAW]
    Source: 'rime-wider/src/accept.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.accept.PAD_DRAW : Result Std.U64 := 1#u64 <<< 31#i32

/-- [rime_wider::accept::PAD_DRAWS]
    Source: 'rime-wider/src/accept.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.accept.PAD_DRAWS : Std.Usize := 4#usize

/-- [rime_wider::accept::PAD_VARIANCE]
    Source: 'rime-wider/src/accept.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.accept.PAD_VARIANCE : Result Std.U128 := do
  let i ← 1#u128 <<< 31#i32
  let i1 ← 1#u128 <<< 59#i32
  let i2 ← i + i1
  let i3 ← 1#u128 <<< 87#i32
  let i4 ← i2 + i3
  let i5 ← 1#u128 <<< 115#i32
  i4 + i5

/-- [rime_wider::accept::weighed]: loop body 1:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime_wider.accept.weighed_loop0_loop0.body
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize) (w : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) y l
    let i ← Array.index_usize a j
    let i1 ← lift (core.convert.num.FromI128I32.from i)
    let i2 ← w * i1
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v l
    let i3 ← Array.index_usize a1 j
    let i4 ← lift (core.convert.num.FromI128I64.from i3)
    let i5 ← i2 * i4
    let s1 ← s + i5
    ok (cont (iter1, s1))

/-- [rime_wider::accept::weighed]: loop 1:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop]
def _root_.rime_wider.accept.weighed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (s : Std.I128) (l : Std.Usize)
  (w : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, s1) => accept.weighed_loop0_loop0.body y v l w iter1 s1)
    (iter, s)

/-- [rime_wider::accept::weighed]: loop body 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime_wider.accept.weighed_loop0.body
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (s : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let w ← if l < params.L
            then ok 1#i128
            else ok 32#i128
    let s1 ←
      accept.weighed_loop0_loop0 { start := 0#usize, «end» := 256#usize } y v s
        l w
    ok (cont (iter1, s1))

/-- [rime_wider::accept::weighed]: loop 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop]
def _root_.rime_wider.accept.weighed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (s : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, s1) => accept.weighed_loop0.body y v iter1 s1)
    (iter, s)

/-- [rime_wider::accept::weighed]:
    Source: 'rime-wider/src/accept.rs' -/
def _root_.rime_wider.accept.weighed
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result Std.I128
  := do
  let i ← params.L + params.K
  accept.weighed_loop0 { start := 0#usize, «end» := i } y v 0#i128

/-- [rime_wider::accept::weighed_self]: loop body 1:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime_wider.accept.weighed_self_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize) (w : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v l
    let i ← Array.index_usize a j
    let i1 ← lift (core.convert.num.FromI128I64.from i)
    let i2 ← w * i1
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v l
    let i3 ← Array.index_usize a1 j
    let i4 ← lift (core.convert.num.FromI128I64.from i3)
    let i5 ← i2 * i4
    let s1 ← s + i5
    ok (cont (iter1, s1))

/-- [rime_wider::accept::weighed_self]: loop 1:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop]
def _root_.rime_wider.accept.weighed_self_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (s : Std.I128) (l : Std.Usize)
  (w : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, s1) => accept.weighed_self_loop0_loop0.body v l w iter1 s1)
    (iter, s)

/-- [rime_wider::accept::weighed_self]: loop body 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime_wider.accept.weighed_self_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (s : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let w ← if l < params.L
            then ok 1#i128
            else ok 32#i128
    let s1 ←
      accept.weighed_self_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        v s l w
    ok (cont (iter1, s1))

/-- [rime_wider::accept::weighed_self]: loop 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop]
def _root_.rime_wider.accept.weighed_self_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (s : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, s1) => accept.weighed_self_loop0.body v iter1 s1)
    (iter, s)

/-- [rime_wider::accept::weighed_self]:
    Source: 'rime-wider/src/accept.rs' -/
def _root_.rime_wider.accept.weighed_self
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) : Result Std.I128 := do
  let i ← params.L + params.K
  accept.weighed_self_loop0 { start := 0#usize, «end» := i } v 0#i128

/-- [rime_wider::accept::pad]: loop body 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime_wider.accept.pad_loop.body
  (g : Slice Std.I32) (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Slice.index_usize g l
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← 14#usize * l
    let i3 ← i1 <<< i2
    let out1 ← lift (core.num.I64.wrapping_add out i3)
    ok (cont (iter1, out1))

/-- [rime_wider::accept::pad]: loop 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop]
def _root_.rime_wider.accept.pad_loop
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I32) (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => accept.pad_loop.body g iter1 out1)
    (iter, out)

/-- [rime_wider::accept::pad]:
    Source: 'rime-wider/src/accept.rs' -/
@[reducible]
def _root_.rime_wider.accept.pad (g : Slice Std.I32) : Result Std.I64 := do
  accept.pad_loop { start := 0#usize, «end» := accept.PAD_DRAWS } g 0#i64

/-- [rime_wider::accept::matched]: loop body 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime_wider.accept.matched_loop.body
  (table : Slice Std.U64) (down : Std.U64) (size : wide.Wide) (step : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.I128) (found : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128 × Std.U64)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let (g, under) ← wide.magnitude gap
    let w ← wide.product g g
    let i ← accept.PAD_VARIANCE
    let w1 ← wide.times w i
    let «over» ← wide.reaches size w1
    let i1 ← lift (~~~ down)
    let i2 ← lift (under ||| «over»)
    let i3 ← lift (i1 &&& i2)
    let i4 ← lift (down &&& under)
    let i5 ← lift (~~~ «over»)
    let i6 ← lift (i4 &&& i5)
    let i7 ← lift (i3 ||| i6)
    let passed ← core.hint.black_box i7
    let i8 ← j + 1#usize
    let i9 ← Slice.index_usize table i8
    let i10 ← Slice.index_usize table j
    let i11 ← lift (core.num.U64.wrapping_sub i9 i10)
    let i12 ← lift (passed &&& i11)
    let found1 ← lift (core.num.U64.wrapping_add found i12)
    let gap1 ← gap + step
    ok (cont (iter1, gap1, found1))

/-- [rime_wider::accept::matched]: loop 0:
    Source: 'rime-wider/src/accept.rs' -/
@[rust_loop]
def _root_.rime_wider.accept.matched_loop
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (down : Std.U64) (size : wide.Wide) (step : Std.I128) (gap : Std.I128)
  (found : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, gap1, found1) => accept.matched_loop.body table down size step
      iter1 gap1 found1)
    (iter, gap, found)

/-- [rime_wider::accept::matched]:
    Source: 'rime-wider/src/accept.rs' -/
def _root_.rime_wider.accept.matched
  (row : params.Row) (numbers : Array Std.U64 3#usize) (table : Slice Std.U64)
  (p : Std.I128) (s : Std.I128) (pad : Std.I64) :
  Result Std.U64
  := do
  let i ← lift (UScalar.hcast .I128 row.variance)
  let z ← 32#i128 * i
  let i1 ← Array.index_usize numbers 0#usize
  let b ← lift (UScalar.hcast .I128 i1)
  let i2 ← Array.index_usize numbers 2#usize
  let m ← lift (UScalar.hcast .I128 i2)
  let i3 ← Array.index_usize numbers 1#usize
  let d ← lift (UScalar.hcast .I128 i3)
  let i4 ← share.scale row
  let scaled ← lift (core.convert.num.FromI128I64.from i4)
  let i5 ← b * b
  let i6 ← i5 * scaled
  let i7 ← i6 * scaled
  let i8 ← i7 * z
  let i9 ← d * d
  let i10 ← i9 * s
  let room ← i8 - i10
  let (room1, below) ← wide.magnitude room
  let i11 ← lift (UScalar.cast .U128 below)
  let i12 ← lift (UScalar.cast .U128 below)
  let i13 ← i12 <<< 64#i32
  let i14 ← lift (i11 ||| i13)
  let i15 ← lift (~~~ i14)
  let room2 ← lift (room1 &&& i15)
  let i16 ← lift (core.convert.num.FromI128I64.from pad)
  let (pad_size, down) ← wide.magnitude i16
  let i17 ← z * m
  let i18 ← i17 * m
  let i19 ← lift (IScalar.hcast .U128 i18)
  let w ← wide.product room2 i19
  let i20 ← pad_size * pad_size
  let size ← wide.times w i20
  let i21 ← lift (down &&& 1#u64)
  let size1 ← wide.less_one size i21
  let i22 ← b * scaled
  let step ← i22 * z
  let i23 ← (-10)#i128 * m
  let i24 ← i23 * step
  let i25 ← m * d
  let i26 ← i25 * p
  let gap ← i24 - i26
  let found ← Slice.index_usize table 0#usize
  let i27 := Slice.len table
  let i28 ← i27 - 1#usize
  accept.matched_loop { start := 0#usize, «end» := i28 } table down size1 step
    gap found

/-- [rime_wider::accept::entry]:
    Source: 'rime-wider/src/accept.rs' -/
def _root_.rime_wider.accept.entry
  (row : params.Row) (p : Std.I128) (s : Std.I128) (pad : Std.I64) :
  Result Std.U64
  := do
  match row.test with
  | params.Test.Matched bound «over» cells table =>
    let s1 := alloc.vec.Vec.deref table
    accept.matched row (Array.make 3#usize [ bound, «over», cells ]) s1 p s pad
  | params.Test.Own _ _ _ _ _ => ok 0#u64
  | params.Test.None => ok 0#u64

/-- [rime_wider::accept::accept]:
    Source: 'rime-wider/src/accept.rs' -/
def _root_.rime_wider.accept.accept (entry : Std.U64) (coin : Std.U64) : Result Std.U8 := do
  let i ← lift (core.convert.num.FromU128U64.from coin)
  let i1 ← lift (core.convert.num.FromU128U64.from entry)
  let i2 ← lift (core.num.U128.wrapping_sub i i1)
  let i3 ← i2 >>> 127#i32
  ok (UScalar.cast .U8 i3)

end rime_wider
