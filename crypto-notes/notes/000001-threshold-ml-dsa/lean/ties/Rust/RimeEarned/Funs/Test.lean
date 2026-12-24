-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedFixed
import Rust.RimeEarned.Funs.CappedWipe
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.ZeroizeSrcLib
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::test::add_turned]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.add_turned_loop0.body
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← e + j
    let i1 ← Array.index_usize sum i
    let i2 ← Array.index_usize x j
    let i3 ← lift (core.num.I64.wrapping_mul i2 sign)
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let i5 ← e + j
    let a ← Array.update sum i5 i4
    ok (cont (iter1, a))

/-- [rime_earned::test::add_turned]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.add_turned_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize)
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => test.add_turned_loop0.body x e sign iter1 sum1)
    (iter, sum)

/-- [rime_earned::test::add_turned]: loop body 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.add_turned_loop1.body
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← e + j
    let i1 ← i - 256#usize
    let i2 ← Array.index_usize sum i1
    let i3 ← Array.index_usize x j
    let i4 ← lift (core.num.I64.wrapping_mul i3 sign)
    let i5 ← lift (core.num.I64.wrapping_sub i2 i4)
    let i6 ← e + j
    let i7 ← i6 - 256#usize
    let a ← Array.update sum i7 i5
    ok (cont (iter1, a))

/-- [rime_earned::test::add_turned]: loop 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.add_turned_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize)
  (x : Array Std.I64 256#usize) (e : Std.Usize) (sign : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => test.add_turned_loop1.body x e sign iter1 sum1)
    (iter, sum)

/-- [rime_earned::test::add_turned]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.add_turned
  (sum : Array Std.I64 256#usize) (x : Array Std.I64 256#usize) (e : Std.Usize)
  (sign : Std.I64) :
  Result (Array Std.I64 256#usize)
  := do
  let i ← 256#usize - e
  let sum1 ←
    test.add_turned_loop0 { start := 0#usize, «end» := i } sum x e sign
  let i1 ← 256#usize - e
  test.add_turned_loop1 { start := i1, «end» := 256#usize } sum1 x e sign

/-- [rime_earned::test::add_product]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.add_product_loop.body
  (c : Array Std.U32 256#usize) (x : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let i ← Array.index_usize c e
    if i = 1#u32
    then let sum1 ← test.add_turned sum x e 1#i64
         ok (cont (iter1, sum1))
    else
      let i1 ← Array.index_usize c e
      let i2 ← mldsa.ring.Q - 1#u32
      if i1 = i2
      then let sum1 ← test.add_turned sum x e (-1)#i64
           ok (cont (iter1, sum1))
      else ok (cont (iter1, sum))

/-- [rime_earned::test::add_product]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize)
  (c : Array Std.U32 256#usize) (x : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => test.add_product_loop.body c x iter1 sum1)
    (iter, sum)

/-- [rime_earned::test::add_product]:
    Source: 'rime-earned/src/test.rs' -/
@[reducible]
def _root_.rime_earned.test.add_product
  (sum : Array Std.I64 256#usize) (c : Array Std.U32 256#usize)
  (x : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  test.add_product_loop { start := 0#usize, «end» := 256#usize } sum c x

/-- [rime_earned::test::shift]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.shift_loop.body
  (c : Array Std.U32 256#usize) (x : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) out l
    let a1 ← Slice.index_usize x l
    let a2 ← test.add_product a c a1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::test::shift]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.shift_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (x : Slice (Array Std.I64 256#usize))
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, out1) => test.shift_loop.body c x iter1 out1)
    (iter, out)

/-- [rime_earned::test::shift]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.shift
  (c : Array Std.U32 256#usize) (x : Slice (Array Std.I64 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#i64
  let i := Slice.len x
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len x
  test.shift_loop { start := 0#usize, «end» := i1 } c x out

/-- [rime_earned::test::wide]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.wide (a : Std.I64) (b : Std.I64) : Result Std.I128 := do
  let i ← lift (core.convert.num.FromI128I64.from a)
  let i1 ← lift (core.convert.num.FromI128I64.from b)
  ok (core.num.I128.wrapping_mul i i1)

/-- [rime_earned::test::squares]: loop body 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.squares_loop0_loop0.body
  (w : Slice (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ← Slice.index_usize w l
    let i ← Array.index_usize a j
    let a1 ← Slice.index_usize w l
    let i1 ← Array.index_usize a1 j
    let i2 ← test.wide i i1
    let sum1 ← lift (core.num.I128.wrapping_add sum i2)
    ok (cont (iter1, sum1))

/-- [rime_earned::test::squares]: loop 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.squares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.I64 256#usize))
  (sum : Std.I128) (l : Std.Usize) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => test.squares_loop0_loop0.body w l iter1 sum1)
    (iter, sum)

/-- [rime_earned::test::squares]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.squares_loop0.body
  (w : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let sum1 ←
      test.squares_loop0_loop0 { start := 0#usize, «end» := 256#usize } w sum l
    ok (cont (iter1, sum1))

/-- [rime_earned::test::squares]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.squares_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.I64 256#usize))
  (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => test.squares_loop0.body w iter1 sum1)
    (iter, sum)

/-- [rime_earned::test::squares]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.squares (w : Slice (Array Std.I64 256#usize)) : Result Std.I128 := do
  let i := Slice.len w
  test.squares_loop0 { start := 0#usize, «end» := i } w 0#i128

/-- [rime_earned::test::along]: loop body 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.along_loop0_loop0.body
  (y : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I64 256#usize))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ← Slice.index_usize y l
    let i ← Array.index_usize a j
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let a1 ← Slice.index_usize w l
    let i2 ← Array.index_usize a1 j
    let i3 ← test.wide i1 i2
    let sum1 ← lift (core.num.I128.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [rime_earned::test::along]: loop 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.along_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I32 256#usize))
  (w : Slice (Array Std.I64 256#usize)) (sum : Std.I128) (l : Std.Usize) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => test.along_loop0_loop0.body y w l iter1 sum1)
    (iter, sum)

/-- [rime_earned::test::along]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.along_loop0.body
  (y : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let sum1 ←
      test.along_loop0_loop0 { start := 0#usize, «end» := 256#usize } y w sum l
    ok (cont (iter1, sum1))

/-- [rime_earned::test::along]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.along_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I32 256#usize))
  (w : Slice (Array Std.I64 256#usize)) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => test.along_loop0.body y w iter1 sum1)
    (iter, sum)

/-- [rime_earned::test::along]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.along
  (y : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I64 256#usize)) :
  Result Std.I128
  := do
  let i := Slice.len w
  test.along_loop0 { start := 0#usize, «end» := i } y w 0#i128

/-- [rime_earned::test::refined]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.refined_loop.body
  (n : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I64 256#usize))
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (square : Std.I128)
  (inner : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128 × Std.I128)
    (Std.I128 × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (square, inner))
  | some x =>
    let l ← params.Places.row { m := i, «at» := v } x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v x
    let j ← lift (core.convert.num.FromUsizeU8.from i1)
    let a ← Slice.index_usize w l
    let i2 ← Array.index_usize a j
    let a1 ← Slice.index_usize w l
    let i3 ← Array.index_usize a1 j
    let i4 ← test.wide i2 i3
    let square1 ← lift (core.num.I128.wrapping_add square i4)
    let a2 ← Slice.index_usize n l
    let i5 ← Array.index_usize a2 j
    let i6 ← lift (core.convert.num.FromI64I32.from i5)
    let a3 ← Slice.index_usize w l
    let i7 ← Array.index_usize a3 j
    let i8 ← test.wide i6 i7
    let inner1 ← lift (core.num.I128.wrapping_add inner i8)
    ok (cont (iter1, square1, inner1))

/-- [rime_earned::test::refined]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.refined_loop
  (iter : core.ops.range.Range Std.Usize) (n : Slice (Array Std.I32 256#usize))
  (w : Slice (Array Std.I64 256#usize)) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (square : Std.I128) (inner : Std.I128) :
  Result (Std.I128 × Std.I128)
  := do
  loop
    (fun (iter1, square1, inner1) => test.refined_loop.body n w i v iter1
      square1 inner1)
    (iter, square, inner)

/-- [rime_earned::test::refined]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.refined
  (n : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I64 256#usize))
  (places : params.Places) :
  Result (Std.I128 × Std.I128)
  := do
  let i := alloc.vec.Vec.len places.at
  test.refined_loop { start := 0#usize, «end» := i } n w places.m places.at
    0#i128 0#i128

/-- [rime_earned::test::times]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.times (k : Std.U64) (x : Std.I128) : Result Std.I128 := do
  let i ← lift (UScalar.hcast .I128 k)
  ok (core.num.I128.wrapping_mul i x)

/-- [rime_earned::test::second]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.second
  (row : params.Row) (zero : Std.I128) (two : Std.I128) (set : Std.I128) :
  Result Std.I128
  := do
  let i ← test.times row.bw zero
  let i1 ← test.times row.ba two
  let i2 ← lift (core.num.I128.wrapping_add i i1)
  let i3 ← row.bb - row.ba
  let i4 ← test.times i3 set
  ok (core.num.I128.wrapping_add i2 i4)

/-- [rime_earned::test::weigh]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.weigh
  (row : params.Row) (one : Std.I128) (zero : Std.I128) (two : Std.I128)
  (set : Std.I128) :
  Result Std.I128
  := do
  let i ← test.times row.b1 one
  let i1 ← test.second row zero two set
  ok (core.num.I128.wrapping_add i i1)

/-- [rime_earned::test::power]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.power
  (row : params.Row) (y : Slice (Array Std.I32 256#usize))
  (n : Slice (Array Std.I32 256#usize)) (w : Slice (Array Std.I64 256#usize))
  (places : params.Places) :
  Result Std.I128
  := do
  let i ← params.Row.l1 row
  let one ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 256#usize)) w { «end» := i }
  let i1 ← params.Row.l1 row
  let two ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) w { start := i1 }
  let den ← params.Row.den row
  let (square, inner) ← test.refined n two places
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I32 256#usize)) n { «end» := 1#usize }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 256#usize)) two { «end» := 1#usize }
  let i2 ← test.along s s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I32
      256#usize)) n { start := 1#usize }
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) two { start := 1#usize }
  let i3 ← test.along s2 s3
  let rest ← test.second row i2 i3 inner
  let i4 ← test.along y one
  let i5 ← test.times row.b1 i4
  let linear ← lift (core.num.I128.wrapping_add i5 rest)
  let i6 ← test.squares one
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 256#usize)) two { «end» := 1#usize }
  let i7 ← test.squares s4
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) two { start := 1#usize }
  let i8 ← test.squares s5
  let energy ← test.weigh row i6 i7 i8 square
  let i9 ← den * den
  let i10 ← lift (UScalar.hcast .I128 row.lm)
  let i11 ← i10 <<< 45#i32
  let fixed1 ← test.times i9 i11
  let i12 ← den <<< 11#i32
  let i13 ← test.times i12 linear
  let i14 ← lift (core.num.I128.wrapping_add i13 energy)
  ok (core.num.I128.wrapping_add i14 fixed1)

/-- [rime_earned::test::inverse]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.inverse (d : Std.U64) : Result Std.U128 := do
  let i ← 1#u128 <<< 64#i32
  let i1 ← lift (core.convert.num.FromU128U64.from d)
  let i2 ← i / i1
  i2 + 1#u128

/-- [rime_earned::test::over]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.over (x : Std.U64) (inverse : Std.U128) : Result Std.U64 := do
  let i ← lift (core.convert.num.FromU128U64.from x)
  let i1 ← lift (core.num.U128.wrapping_mul i inverse)
  let i2 ← i1 >>> 64#i32
  ok (UScalar.cast .U64 i2)

/-- [rime_earned::test::divided]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.divided_loop.body
  (x : Std.U128) (d : Std.U64) (inv : Std.U128)
  (iter : core.ops.range.Range Std.U32) (out : Std.U128) (left : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U128 × Std.U64)
    Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some step =>
    let i ← left <<< 32#i32
    let i1 ← 32#u32 * step
    let i2 ← 96#u32 - i1
    let i3 ← x >>> i2
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← lift (core.convert.num.FromU64U32.from i4)
    let word ← lift (i ||| i5)
    let whole ← test.over word inv
    let i6 ← lift (core.num.U64.wrapping_mul whole d)
    let left1 ← lift (core.num.U64.wrapping_sub word i6)
    let i7 ← out <<< 32#i32
    let i8 ← lift (core.convert.num.FromU128U64.from whole)
    let out1 ← lift (i7 ||| i8)
    ok (cont (iter1, out1, left1))

/-- [rime_earned::test::divided]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.divided_loop
  (iter : core.ops.range.Range Std.U32) (x : Std.U128) (d : Std.U64)
  (inv : Std.U128) (out : Std.U128) (left : Std.U64) :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1, left1) => test.divided_loop.body x d inv iter1 out1
      left1)
    (iter, out, left)

/-- [rime_earned::test::divided]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.divided (x : Std.U128) (d : Std.U64) : Result Std.U128 := do
  let inv ← test.inverse d
  test.divided_loop { start := 0#u32, «end» := 4#u32 } x d inv 0#u128 0#u64

/-- [rime_earned::test::reduced]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.reduced (row : params.Row) (e : Std.I128) : Result Std.I128 := do
  let i ← params.Row.den row
  let i1 ← params.Row.den row
  let i2 ← core.num.U64.trailing_zeros i1
  let odd ← i >>> i2
  let den ← params.Row.den row
  let i3 ← e >>> 127#i32
  let i4 ← lift (IScalar.hcast .U128 i3)
  let negative ← core.hint.black_box i4
  let i5 ← lift (IScalar.hcast .U128 e)
  let i6 ← lift (~~~ negative)
  let i7 ← lift (i5 &&& i6)
  let i8 ← den * den
  let i9 ← i8 - 1#u64
  let i10 ← lift (core.convert.num.FromU128U64.from i9)
  let up ← lift (core.num.U128.wrapping_add i7 i10)
  let i11 ← core.num.U64.trailing_zeros den
  let i12 ← 2#u32 * i11
  let i13 ← up >>> i12
  let i14 ← test.divided i13 odd
  let i15 ← test.divided i14 odd
  let i16 ← i15 <<< 20#i32
  ok (UScalar.hcast .I128 i16)

/-- [rime_earned::test::exponent]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.exponent
  (row : params.Row) (rest : Slice (Array Std.I64 256#usize))
  (c : Array Std.U32 256#usize) (y : Slice (Array Std.I32 256#usize))
  (n : Slice (Array Std.I32 256#usize)) (places : params.Places) :
  Result Std.I128
  := do
  let w ← test.shift c rest
  let s := alloc.vec.Vec.deref w
  let i ← test.power row y n s places
  test.reduced row i

/-- [rime_earned::test::reach]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.reach (row : params.Row) (r : Std.U64) : Result Std.I64 := do
  let i ← 400#u64 * r
  let i1 ← i - 1#u64
  let i2 ← core.num.U64.isqrt i1
  let i3 ← i2 + 1#u64
  let i4 ← params.Row.den row
  let i5 ← i3 * i4
  ok (UScalar.hcast .I64 i5)

/-- [rime_earned::test::beyond]: loop body 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.beyond_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (bound : Std.I64) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (any : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some j =>
    let a ← Slice.index_usize x l
    let i ← Array.index_usize a j
    let i1 ← lift (core.num.I64.wrapping_sub bound i)
    let a1 ← Slice.index_usize x l
    let i2 ← Array.index_usize a1 j
    let i3 ← lift (core.num.I64.wrapping_add bound i2)
    let i4 ← lift (i1 ||| i3)
    let any1 ← lift (any ||| i4)
    ok (cont (iter1, any1))

/-- [rime_earned::test::beyond]: loop 1:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.beyond_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (bound : Std.I64) (any : Std.I64) (l : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, any1) => test.beyond_loop0_loop0.body x bound l iter1 any1)
    (iter, any)

/-- [rime_earned::test::beyond]: loop body 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop_body]
def _root_.rime_earned.test.beyond_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (bound : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (any : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some l =>
    let any1 ←
      test.beyond_loop0_loop0 { start := 0#usize, «end» := 256#usize } x bound
        any l
    ok (cont (iter1, any1))

/-- [rime_earned::test::beyond]: loop 0:
    Source: 'rime-earned/src/test.rs' -/
@[rust_loop]
def _root_.rime_earned.test.beyond_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (bound : Std.I64) (any : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, any1) => test.beyond_loop0.body x bound iter1 any1)
    (iter, any)

/-- [rime_earned::test::beyond]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.beyond
  (x : Slice (Array Std.I64 256#usize)) (bound : Std.I64) :
  Result Std.I64
  := do
  let i := Slice.len x
  test.beyond_loop0 { start := 0#usize, «end» := i } x bound 0#i64

/-- [rime_earned::test::in_range]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.in_range
  (row : params.Row) (x : Slice (Array Std.I64 256#usize)) : Result Bool := do
  let i ← params.Row.l1 row
  let one ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 256#usize)) x { «end» := i }
  let i1 ← params.Row.l1 row
  let two ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) x { start := i1 }
  let i2 ← test.reach row row.x1
  let i3 ← test.beyond one i2
  let i4 ← test.reach row row.x2
  let i5 ← test.beyond two i4
  let i6 ← lift (i3 ||| i5)
  let i7 ← i6 >>> 63#i32
  let i8 ← core.hint.black_box i7
  ok (i8 = 0#i64)

/-- [rime_earned::test::chance]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.chance (e : Std.U128) : Result Std.U128 := do
  let i ← e <<< 35#i32
  let i1 ← capped.fixed.exp_down i 11#u32 7#usize
  let i2 ← i1 >>> 31#i32
  let i3 ← 1#u128 <<< 24#i32
  let less ← lift (core.num.U128.wrapping_sub i2 i3)
  let i4 ← less >>> 127#i32
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← lift (i5 ^^^ 1#u64)
  let i7 ← capped.fixed.mask i6
  ok (less &&& i7)

/-- [rime_earned::test::accept]:
    Source: 'rime-earned/src/test.rs' -/
def _root_.rime_earned.test.accept (e : Std.I128) (bytes : Slice Std.U8) : Result Bool := do
  let i ← lift (core.num.I128.wrapping_sub e 1#i128)
  let i1 ← lift (IScalar.hcast .U128 i)
  let i2 ← i1 >>> 127#i32
  let sure ← lift (UScalar.cast .U64 i2)
  let i3 ← 1#i128 <<< 87#i32
  let i4 ← lift (core.num.I128.wrapping_sub e i3)
  let i5 ← lift (IScalar.hcast .U128 i4)
  let i6 ← i5 >>> 127#i32
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← lift (~~~ sure)
  let inside ← lift (i7 &&& i8)
  let i9 ← lift (IScalar.hcast .U128 e)
  let i10 ← capped.fixed.mask inside
  let i11 ← lift (i9 &&& i10)
  let i12 ← test.chance i11
  let i13 ← capped.fixed.mask inside
  let threshold ← lift (i12 &&& i13)
  let i14 ← capped.fixed.coin bytes 0#usize
  let i15 ← lift (core.num.U128.wrapping_sub i14 threshold)
  let i16 ← i15 >>> 127#i32
  let i17 ← lift (UScalar.cast .U64 i16)
  let i18 ← lift (sure ||| i17)
  ok (i18 = 1#u64)

end rime_earned
