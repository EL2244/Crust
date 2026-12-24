-- Written by code/translate.sh from the crate quorum-lock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.QuorumLock.Types
import Rust.QuorumLock.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace quorum_lock

variable [X : Ext]

/-- Trait implementation: [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T; N]}]
    Source: 'core/src/array/equality.rs' -/
@[reducible]
def _root_.quorum_lock.Array.Insts.CoreCmpPartialEqArray {T : Type} {U : Type} (N : Std.Usize)
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Array T N)
  (Array U N) := {
  eq := core.array.equality.PartialEqArray.eq cmpPartialEqInst
  ne := core.array.equality.PartialEqArray.ne cmpPartialEqInst
}

/-- Trait implementation: [core::slice::cmp::{impl core::cmp::PartialEq<[U]> for [T]}]
    Source: 'core/src/slice/cmp.rs' -/
@[reducible]
impl_def Slice.Insts.CoreCmpPartialEqSlice {T : Type} {U : Type}
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Slice T)
  (Slice U) := {
  eq := core.slice.cmp.PartialEqSlice.eq cmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
    cmpPartialEqInst)
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.U32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [quorum_lock::field::BYTES]
    Source: 'quorum-lock/src/field.rs' -/
@[global_simps, irreducible] def _root_.quorum_lock.field.BYTES : Std.Usize := 26#usize

/-- [quorum_lock::field::ZERO]
    Source: 'quorum-lock/src/field.rs' -/
@[global_simps, irreducible]
def _root_.quorum_lock.field.ZERO : Array Std.U32 9#usize := Array.repeat 9#usize 0#u32

/-- [quorum_lock::field::point]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock.field.point (index : Std.Usize) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 index)
  i + 1#u32

/-- [quorum_lock::field::scale_add]: loop body 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.field.scale_add_loop.body
  (a : Array Std.U32 9#usize) (x : Std.U32) (c : Array Std.U32 9#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Array.index_usize a k
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (UScalar.cast .U64 x)
    let i3 ← i1 * i2
    let i4 ← Array.index_usize c k
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← i3 + i5
    let i7 ← mldsa.ring.reduce i6
    let a1 ← Array.update out k i7
    ok (cont (iter1, a1))

/-- [quorum_lock::field::scale_add]: loop 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop]
def _root_.quorum_lock.field.scale_add_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 9#usize)
  (x : Std.U32) (c : Array Std.U32 9#usize) (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, out1) => field.scale_add_loop.body a x c iter1 out1)
    (iter, out)

/-- [quorum_lock::field::scale_add]:
    Source: 'quorum-lock/src/field.rs' -/
@[reducible]
def _root_.quorum_lock.field.scale_add
  (a : Array Std.U32 9#usize) (x : Std.U32) (c : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  field.scale_add_loop { start := 0#usize, «end» := 9#usize } a x c field.ZERO

/-- [quorum_lock::field::mul_add]: loop body 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.field.mul_add_loop.body
  (b : Array Std.U32 9#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U32 9#usize) (p : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize) × (Array Std.U32 9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize b k
    let sum1 ← field.scale_add p i sum
    let i1 ← Array.index_usize p 8#usize
    let i2 ← mldsa.ring.mul i1 10#u32
    let i3 ← Array.index_usize p 0#usize
    let i4 ← Array.index_usize p 1#usize
    let i5 ← Array.index_usize p 2#usize
    let i6 ← Array.index_usize p 3#usize
    let i7 ← Array.index_usize p 4#usize
    let i8 ← Array.index_usize p 5#usize
    let i9 ← Array.index_usize p 6#usize
    let i10 ← Array.index_usize p 7#usize
    ok (cont (iter1, sum1,
      Array.make 9#usize [ i2, i3, i4, i5, i6, i7, i8, i9, i10 ]))

/-- [quorum_lock::field::mul_add]: loop 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop]
def _root_.quorum_lock.field.mul_add_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U32 9#usize)
  (sum : Array Std.U32 9#usize) (p : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, sum1, p1) => field.mul_add_loop.body b iter1 sum1 p1)
    (iter, sum, p)

/-- [quorum_lock::field::mul_add]:
    Source: 'quorum-lock/src/field.rs' -/
@[reducible]
def _root_.quorum_lock.field.mul_add
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize)
  (c : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  field.mul_add_loop { start := 0#usize, «end» := 9#usize } b c a

/-- [quorum_lock::field::eval]: loop body 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.field.eval_loop.body
  (c : Slice (Array Std.U32 9#usize)) (start : Std.Usize) (step : Std.Usize)
  (x : Std.U32) (value : Array Std.U32 9#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.U32 9#usize) × Std.Usize) (Array Std.U32
    9#usize))
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let i ← k1 * step
    let i1 ← start + i
    let a ← Slice.index_usize c i1
    let value1 ← field.scale_add value x a
    ok (cont (value1, k1))
  else ok (done value)

/-- [quorum_lock::field::eval]: loop 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop]
def _root_.quorum_lock.field.eval_loop
  (c : Slice (Array Std.U32 9#usize)) (start : Std.Usize) (step : Std.Usize)
  (x : Std.U32) (value : Array Std.U32 9#usize) (k : Std.Usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (value1, k1) => field.eval_loop.body c start step x value1 k1)
    (value, k)

/-- [quorum_lock::field::eval]:
    Source: 'quorum-lock/src/field.rs' -/
@[reducible]
def _root_.quorum_lock.field.eval
  (c : Slice (Array Std.U32 9#usize)) (start : Std.Usize) (step : Std.Usize)
  (count : Std.Usize) (x : Std.U32) :
  Result (Array Std.U32 9#usize)
  := do
  field.eval_loop c start step x field.ZERO count

/-- [quorum_lock::field::invert]: loop body 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.field.invert_loop.body
  (power : Std.U32) (square : Std.U32) (e : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if e > 0#u32
  then
    let i ← e % 2#u32
    let power1 ← if i = 1#u32
                 then mldsa.ring.mul power square
                 else ok power
    let square1 ← mldsa.ring.mul square square
    let e1 ← e / 2#u32
    ok (cont (power1, square1, e1))
  else ok (done power)

/-- [quorum_lock::field::invert]: loop 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop]
def _root_.quorum_lock.field.invert_loop
  (power : Std.U32) (square : Std.U32) (e : Std.U32) : Result Std.U32 := do
  loop
    (fun (power1, square1, e1) => field.invert_loop.body power1 square1 e1)
    (power, square, e)

/-- [quorum_lock::field::invert]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock.field.invert (a : Std.U32) : Result Std.U32 := do
  let e ← mldsa.ring.Q - 2#u32
  field.invert_loop 1#u32 a e

/-- [quorum_lock::field::weight]: loop body 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.field.weight_loop.body
  (set : Array Bool 200#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some m =>
    let b ← Array.index_usize set m
    if b
    then
      if m != j
      then
        let i ← field.point m
        let above1 ← mldsa.ring.mul above i
        let i1 ← field.point m
        let i2 ← field.point j
        let i3 ← mldsa.ring.sub i1 i2
        let below1 ← mldsa.ring.mul below i3
        ok (cont (iter1, above1, below1))
      else ok (cont (iter1, above, below))
    else ok (cont (iter1, above, below))

/-- [quorum_lock::field::weight]: loop 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop]
def _root_.quorum_lock.field.weight_loop
  (iter : core.ops.range.Range Std.Usize) (set : Array Bool 200#usize)
  (j : Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => field.weight_loop.body set j iter1 above1
      below1)
    (iter, above, below)

/-- [quorum_lock::field::weight]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock.field.weight
  (set : Array Bool 200#usize) (n : Std.Usize) (j : Std.Usize) :
  Result Std.U32
  := do
  let (above, below) ←
    field.weight_loop { start := 0#usize, «end» := n } set j 1#u32 1#u32
  let i ← field.invert below
  mldsa.ring.mul above i

/-- [quorum_lock::field::encode]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock.field.encode
  (a : Array Std.U32 9#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 23#i32
  let i5 ← i1 + i4
  let i6 ← Array.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← i7 <<< 46#i32
  let i9 ← i5 + i8
  let i10 ← Array.index_usize a 3#usize
  let i11 ← lift (UScalar.cast .U128 i10)
  let i12 ← i11 <<< 69#i32
  let low ← i9 + i12
  let i13 ← Array.index_usize a 4#usize
  let i14 ← lift (UScalar.cast .U128 i13)
  let i15 ← i14 <<< 92#i32
  let i16 ← low + i15
  let i17 ← Array.index_usize a 5#usize
  let i18 ← i17 % 8192#u32
  let i19 ← lift (UScalar.cast .U128 i18)
  let i20 ← i19 <<< 115#i32
  let low1 ← i16 + i20
  let i21 ← Array.index_usize a 5#usize
  let i22 ← i21 / 8192#u32
  let i23 ← lift (UScalar.cast .U128 i22)
  let i24 ← Array.index_usize a 6#usize
  let i25 ← lift (UScalar.cast .U128 i24)
  let i26 ← i25 <<< 10#i32
  let i27 ← i23 + i26
  let i28 ← Array.index_usize a 7#usize
  let i29 ← lift (UScalar.cast .U128 i28)
  let i30 ← i29 <<< 33#i32
  let i31 ← i27 + i30
  let i32 ← Array.index_usize a 8#usize
  let i33 ← lift (UScalar.cast .U128 i32)
  let i34 ← i33 <<< 56#i32
  let high ← i31 + i34
  let a1 ← lift (core.num.U128.to_le_bytes low1)
  let s ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a2 ← lift (core.num.U128.to_le_bytes high)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a2
      { «end» := 10#usize }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [quorum_lock::field::bits]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock.field.bits (x : Std.U128) («from» : Std.U32) : Result Std.U32 := do
  let i ← x >>> «from»
  let i1 ← 1#u128 <<< 23#i32
  let i2 ← i % i1
  ok (UScalar.cast .U32 i2)

/-- [quorum_lock::field::read]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock.field.read
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U32 9#usize)
  := do
  let low := Array.repeat 16#usize 0#u8
  let high := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut low)
  let i ← «at» + 16#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) high
      { «end» := 10#usize }
  let i1 ← «at» + 16#usize
  let i2 ← «at» + 26#usize
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := i1, «end» := i2 }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let low1 := to_slice_mut_back s2
  let low2 ← lift (core.num.U128.from_le_bytes low1)
  let high1 := index_mut_back s5
  let high2 ← lift (core.num.U128.from_le_bytes high1)
  let i3 ← low2 >>> 115#i32
  let i4 ← lift (UScalar.cast .U32 i3)
  let i5 ← high2 % 1024#u128
  let i6 ← lift (UScalar.cast .U32 i5)
  let i7 ← i6 * 8192#u32
  let middle ← i4 + i7
  let a ← field.bits low2 0#u32
  let b ← field.bits low2 23#u32
  let c ← field.bits low2 46#u32
  let d ← field.bits low2 69#u32
  let e ← field.bits low2 92#u32
  let i8 ← field.bits high2 10#u32
  let i9 ← field.bits high2 33#u32
  let i10 ← high2 >>> 56#i32
  let i11 ← lift (UScalar.cast .U32 i10)
  ok (Array.make 9#usize [ a, b, c, d, e, middle, i8, i9, i11 ])

/-- [quorum_lock::field::decode]: loop body 1:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.field.decode_loop0_loop0.body
  (a : Array Std.U32 9#usize) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some k =>
    let i ← mldsa.ring.Q - 1#u32
    let i1 ← Array.index_usize a k
    let i2 ← lift (core.num.U32.wrapping_sub i i1)
    let i3 ← i2 >>> 31#i32
    let over1 ← lift («over» ||| i3)
    ok (cont (iter1, over1))

/-- [quorum_lock::field::decode]: loop 1:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop]
def _root_.quorum_lock.field.decode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U32)
  (a : Array Std.U32 9#usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) => field.decode_loop0_loop0.body a iter1 over1)
    (iter, «over»)

/-- [quorum_lock::field::decode]: loop body 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.field.decode_loop0.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize)) × Std.U32) ((alloc.vec.Vec (Array Std.U32 9#usize)) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over»))
  | some m =>
    let i ← field.BYTES * m
    let i1 ← «at» + i
    let a ← field.read bytes i1
    let over1 ←
      field.decode_loop0_loop0 { start := 0#usize, «end» := 9#usize } «over» a
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1, over1))

/-- [quorum_lock::field::decode]: loop 0:
    Source: 'quorum-lock/src/field.rs' -/
@[rust_loop]
def _root_.quorum_lock.field.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec (Array Std.U32 9#usize))
  («over» : Std.U32) :
  Result ((alloc.vec.Vec (Array Std.U32 9#usize)) × Std.U32)
  := do
  loop
    (fun (iter1, out1, over1) => field.decode_loop0.body bytes «at» iter1 out1
      over1)
    (iter, out, «over»)

/-- [quorum_lock::field::decode]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock.field.decode
  (bytes : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) count
  let (out1, «over») ←
    field.decode_loop0 { start := 0#usize, «end» := count } bytes «at» out
      0#u32
  let i ← ct.open core.marker.CopyU32 «over»
  if i != 0#u32
  then
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
        out1
    ok none
  else ok (some out1)

/-- [quorum_lock::MAX_N]
    Source: 'quorum-lock/src/lib.rs' -/
@[global_simps, irreducible] def MAX_N : Std.Usize := 200#usize

/-- [quorum_lock::K]
    Source: 'quorum-lock/src/lib.rs' -/
@[global_simps, irreducible] def K : Std.Usize := 5#usize

/-- [quorum_lock::TAG]
    Source: 'quorum-lock/src/lib.rs' -/
@[global_simps, irreducible] def TAG : Std.Usize := 10#usize

/-- [quorum_lock::MAX_PAYLOAD]
    Source: 'quorum-lock/src/lib.rs' -/
@[global_simps, irreducible]
def MAX_PAYLOAD : Result Std.Usize := 1#usize <<< 20#i32

/-- [quorum_lock::{impl core::clone::Clone for quorum_lock::Abort}::clone]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [quorum_lock::{impl core::clone::Clone for quorum_lock::Abort}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [quorum_lock::{impl core::marker::Copy for quorum_lock::Abort}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- [quorum_lock::{impl core::fmt::Debug for quorum_lock::Abort}::fmt]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | Abort.Params => core.fmt.Formatter.write_str f (Rust.toStr "Params")
  | Abort.Malformed => core.fmt.Formatter.write_str f (Rust.toStr "Malformed")
  | Abort.Closed => core.fmt.Formatter.write_str f (Rust.toStr "Closed")

/-- Trait implementation: [quorum_lock::{impl core::fmt::Debug for quorum_lock::Abort}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [quorum_lock::{impl core::marker::StructuralPartialEq for quorum_lock::Abort}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [quorum_lock::{impl core::cmp::PartialEq<quorum_lock::Abort> for quorum_lock::Abort}::eq]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [quorum_lock::{impl core::cmp::PartialEq<quorum_lock::Abort> for quorum_lock::Abort}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [quorum_lock::{impl core::cmp::Eq for quorum_lock::Abort}::assert_fields_are_eq]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [quorum_lock::{impl core::cmp::Eq for quorum_lock::Abort}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [quorum_lock::{impl core::clone::Clone for quorum_lock::Params}::clone]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.Insts.CoreCloneClone.clone (self : Params) : Result Params := do
  ok self

/-- Trait implementation: [quorum_lock::{impl core::clone::Clone for quorum_lock::Params}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Params.Insts.CoreCloneClone : core.clone.Clone Params := {
  clone := Params.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [quorum_lock::{impl core::marker::Copy for quorum_lock::Params}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Params.Insts.CoreMarkerCopy : core.marker.Copy Params := {
  cloneInst := Params.Insts.CoreCloneClone
}

/-- [quorum_lock::{impl core::fmt::Debug for quorum_lock::Params}::fmt]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.Insts.CoreFmtDebug.fmt
  (self : Params) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.n
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.f
  let dyn2 := Dyn.mk _ core.fmt.DebugUsize self.terms
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.tag
  let dyn4 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) self.payload
  core.fmt.Formatter.debug_struct_field5_finish f (Rust.toStr "Params") (Rust.toStr "n")
    dyn (Rust.toStr "f") dyn1 (Rust.toStr "terms") dyn2 (Rust.toStr "tag") dyn3 (Rust.toStr
    "payload") dyn4

/-- Trait implementation: [quorum_lock::{impl core::fmt::Debug for quorum_lock::Params}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Params.Insts.CoreFmtDebug : core.fmt.Debug Params := {
  fmt := Params.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [quorum_lock::{impl core::marker::StructuralPartialEq for quorum_lock::Params}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Params.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq Params := {
}

/-- [quorum_lock::{impl core::cmp::PartialEq<quorum_lock::Params> for quorum_lock::Params}::eq]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.Insts.CoreCmpPartialEqParams.eq
  (self : Params) (other : Params) : Result Bool := do
  if self.n = other.n
  then
    if self.f = other.f
    then
      if self.terms = other.terms
      then
        if self.tag = other.tag
        then ok (self.payload = other.payload)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [quorum_lock::{impl core::cmp::PartialEq<quorum_lock::Params> for quorum_lock::Params}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
impl_def Params.Insts.CoreCmpPartialEqParams : core.cmp.PartialEq Params Params
  := {
  eq := Params.Insts.CoreCmpPartialEqParams.eq
  ne := core.cmp.PartialEq.ne.trait_default Params.Insts.CoreCmpPartialEqParams
}

/-- [quorum_lock::{impl core::cmp::Eq for quorum_lock::Params}::assert_fields_are_eq]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Params) : Result Unit := do
  ok ()

/-- Trait implementation: [quorum_lock::{impl core::cmp::Eq for quorum_lock::Params}]
    Source: 'quorum-lock/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.Params.Insts.CoreCmpEq : core.cmp.Eq Params := {
  partialEqInst := Params.Insts.CoreCmpPartialEqParams
  assert_fields_are_eq := Params.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [quorum_lock::{quorum_lock::Params}::weakened]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.weakened
  (n : Std.Usize) (payload : Std.Usize) (terms : Std.Usize) (tag : Std.Usize) :
  Result (core.result.Result Params Abort)
  := do
  if n = 0#usize
  then ok (core.result.Result.Err Abort.Params)
  else
    if n > MAX_N
    then ok (core.result.Result.Err Abort.Params)
    else
      let i ← MAX_PAYLOAD
      if payload > i
      then ok (core.result.Result.Err Abort.Params)
      else
        if terms > K
        then ok (core.result.Result.Err Abort.Params)
        else
          if tag > 32#usize
          then ok (core.result.Result.Err Abort.Params)
          else
            let i1 ← n - 1#usize
            let i2 ← i1 / 3#usize
            ok (core.result.Result.Ok { n, f := i2, terms, tag, payload })

/-- [quorum_lock::{quorum_lock::Params}::new]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.new
  (n : Std.Usize) (payload : Std.Usize) :
  Result (core.result.Result Params Abort)
  := do
  Params.weakened n payload K TAG

/-- [quorum_lock::{quorum_lock::Params}::n]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.impl.n (self : Params) : Result Std.Usize := do
  ok self.n

/-- [quorum_lock::{quorum_lock::Params}::f]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.impl.f (self : Params) : Result Std.Usize := do
  ok self.f

/-- [quorum_lock::{quorum_lock::Params}::t]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.t (self : Params) : Result Std.Usize := do
  self.n - self.f

/-- [quorum_lock::{quorum_lock::Params}::vote_len]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.vote_len (self : Params) : Result Std.Usize := do
  let i ← self.f + 1#usize
  let i1 ← field.BYTES * i
  let i2 ← 40#usize + i1
  let i3 ← self.tag * self.n
  let i4 ← i2 + i3
  i4 + self.payload

/-- [quorum_lock::{quorum_lock::Params}::share_len]:
    Source: 'quorum-lock/src/lib.rs' -/
def _root_.quorum_lock.Params.share_len (self : Params) : Result Std.Usize := do
  let i ← self.terms + 1#usize
  let i1 ← field.BYTES * i
  let i2 ← self.n + 1#usize
  i1 * i2

/-- [quorum_lock::open::add_row]: loop body 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.add_row_loop.body
  (weight : Std.U32) (vote1 : vote.Vote)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice (Array Std.U32 9#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    9#usize))) (Slice (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        9#usize)) vote1.row e
    let a1 ← Slice.index_usize sum e
    let a2 ← field.scale_add a weight a1
    let s ← Slice.update sum e a2
    ok (cont (iter1, s))

/-- [quorum_lock::open::add_row]: loop 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice (Array Std.U32 9#usize))
  (weight : Std.U32) (vote1 : vote.Vote) :
  Result (Slice (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, sum1) => open.add_row_loop.body weight vote1 iter1 sum1)
    (iter, sum)

/-- [quorum_lock::open::add_row]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.add_row
  (sum : Slice (Array Std.U32 9#usize)) (vote1 : Option vote.Vote)
  (weight : Std.U32) :
  Result (Slice (Array Std.U32 9#usize))
  := do
  match vote1 with
  | none => ok sum
  | some vote2 =>
    let i := Slice.len sum
    open.add_row_loop { start := 0#usize, «end» := i } sum weight vote2

/-- [quorum_lock::vote::{quorum_lock::vote::Vote}::passes]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.passes
  (self : vote.Vote) (digest : Array Std.U8 48#usize) (i : Std.Usize)
  (keys : Slice (Array Std.U32 9#usize)) :
  Result Bool
  := do
  if i >= MAX_N
  then ok false
  else
    let i1 := Slice.len keys
    let i2 ← field.point i
    let key ← field.eval keys 0#usize 1#usize i1 i2
    let i3 ← lift (UScalar.cast .U8 i)
    let i4 ← i3 + 1#u8
    let a ← hash.check digest self.salt i4 key
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a self.check

/-- [quorum_lock::open::passes]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.passes
  (vote1 : Option vote.Vote) (digest : Array Std.U8 48#usize) (i : Std.Usize)
  (keys : Slice (Array Std.U32 9#usize)) :
  Result Bool
  := do
  match vote1 with
  | none => ok false
  | some vote2 => vote.Vote.passes vote2 digest i keys

/-- [quorum_lock::search::size]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.size_loop.body
  (w : Array Bool 200#usize) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some x =>
    let b ← Array.index_usize w x
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [quorum_lock::search::size]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.size_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Bool 200#usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => search.size_loop.body w iter1 count1)
    (iter, count)

/-- [quorum_lock::search::size]:
    Source: 'quorum-lock/src/search.rs' -/
@[reducible]
def _root_.quorum_lock.search.size
  (w : Array Bool 200#usize) (n : Std.Usize) : Result Std.Usize := do
  search.size_loop { start := 0#usize, «end» := n } w 0#usize

/-- [quorum_lock::open::test]: loop body 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.test_loop0.body
  (i : Std.Usize) (votes : Slice (Option vote.Vote))
  (set : Array Bool 200#usize) (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some j =>
    let b ← Array.index_usize set j
    if b
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys)
      let o1 ← Slice.index_usize votes j
      let i1 ← field.weight set i j
      let s1 ← open.add_row s o1 i1
      let keys1 := deref_mut_back s1
      ok (cont (iter1, keys1))
    else ok (cont (iter1, keys))

/-- [quorum_lock::open::test]: loop 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.test_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (votes : Slice (Option vote.Vote)) (set : Array Bool 200#usize)
  (keys : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, keys1) => open.test_loop0.body i votes set iter1 keys1)
    (iter, keys)

/-- [quorum_lock::open::test]: loop body 1:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.test_loop1.body
  (digest : Array Std.U8 48#usize) (votes : Slice (Option vote.Vote))
  (keys : alloc.vec.Vec (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (passed : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize)) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done passed)
  | some i =>
    let o1 ← Slice.index_usize votes i
    let s := alloc.vec.Vec.deref keys
    let b ← open.passes o1 digest i s
    let a ← Array.update passed i b
    ok (cont (iter1, a))

/-- [quorum_lock::open::test]: loop 1:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.test_loop1
  (iter : core.ops.range.Range Std.Usize) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote))
  (keys : alloc.vec.Vec (Array Std.U32 9#usize))
  (passed : Array Bool 200#usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, passed1) => open.test_loop1.body digest votes keys iter1
      passed1)
    (iter, passed)

/-- [quorum_lock::open::test]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.test
  (p : Params) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote)) (set : Array Bool 200#usize) :
  Result (Option (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let i ← p.f + 1#usize
  let keys ←
    alloc.vec.from_elem (core.clone.CloneArray 9#usize core.clone.CloneU32)
      field.ZERO i
  let keys1 ←
    open.test_loop0 { start := 0#usize, «end» := p.n } p.n votes set keys
  let passed := Array.repeat 200#usize false
  let passed1 ←
    open.test_loop1 { start := 0#usize, «end» := p.n } digest votes keys1
      passed
  let i1 ← search.size passed1 p.n
  let i2 ← Params.t p
  if i1 >= i2
  then ok (some keys1)
  else ok none

/-- [quorum_lock::vote::{quorum_lock::vote::Vote}::rejects]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.rejects
  (self : vote.Vote) (p : Params) (digest : Array Std.U8 48#usize)
  (i : Std.Usize) (j : Std.Usize) (row : Slice (Array Std.U32 9#usize)) :
  Result Bool
  := do
  if i >= p.n
  then ok true
  else
    if j >= p.n
    then ok true
    else
      let i1 := alloc.vec.Vec.len self.tags
      let i2 ← p.tag * p.n
      if i1 != i2
      then ok true
      else
        let i3 := Slice.len row
        let i4 ← field.point i
        let value ← field.eval row 0#usize 1#usize i3 i4
        let i5 ← lift (UScalar.cast .U8 i)
        let i6 ← i5 + 1#u8
        let i7 ← lift (UScalar.cast .U8 j)
        let i8 ← i7 + 1#u8
        let tag ← hash.tag digest self.salt i6 i8 value p.tag
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U8) tag ()
        let i9 ← j * p.tag
        let i10 ← j + 1#usize
        let i11 ← i10 * p.tag
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) self.tags { start := i9, «end» := i11 }
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1

/-- [quorum_lock::open::rejects]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.rejects
  (p : Params) (digest : Array Std.U8 48#usize) (voter : vote.Vote)
  (i : Std.Usize) (other : Option vote.Vote) (j : Std.Usize) :
  Result Bool
  := do
  match other with
  | none => ok false
  | some other1 =>
    let s := alloc.vec.Vec.deref other1.row
    vote.Vote.rejects voter p digest i j s

/-- [quorum_lock::open::rejected_by]: loop body 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.rejected_by_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote)) (i5 : Std.Usize) (voter : vote.Vote)
  (iter : core.ops.range.Range Std.Usize) (out : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize)) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← Slice.index_usize votes j
    let b ←
      open.rejects { n := i, f := i1, terms := i2, tag := i3, payload := i4 }
        digest voter i5 o1 j
    let a ← Array.update out j b
    ok (cont (iter1, a))

/-- [quorum_lock::open::rejected_by]: loop 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.rejected_by_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (digest : Array Std.U8 48#usize) (votes : Slice (Option vote.Vote))
  (i5 : Std.Usize) (out : Array Bool 200#usize) (voter : vote.Vote) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, out1) => open.rejected_by_loop.body i i1 i2 i3 i4 digest votes
      i5 voter iter1 out1)
    (iter, out)

/-- [quorum_lock::open::rejected_by]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.rejected_by
  (p : Params) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote)) (i : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  let out := Array.repeat 200#usize false
  let o ← Slice.index_usize votes i
  match o with
  | none => ok out
  | some voter =>
    open.rejected_by_loop { start := 0#usize, «end» := p.n } p.n p.f 
      p.terms p.tag p.payload digest votes i out voter

/-- [quorum_lock::search::accuses]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.accuses_loop.body
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize) (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some j =>
    if any
    then ok (cont (iter1, true))
    else
      let b ← Array.index_usize w j
      if b
      then
        let a ← Slice.index_usize rej x
        let any1 ← Array.index_usize a j
        ok (cont (iter1, any1))
      else ok (cont (iter1, false))

/-- [quorum_lock::search::accuses]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.accuses_loop
  (iter : core.ops.range.Range Std.Usize) (rej : Slice (Array Bool 200#usize))
  (w : Array Bool 200#usize) (x : Std.Usize) (any : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, any1) => search.accuses_loop.body rej w x iter1 any1)
    (iter, any)

/-- [quorum_lock::search::accuses]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.accuses
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (x : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len rej
  search.accuses_loop { start := 0#usize, «end» := i } rej w x false

/-- [quorum_lock::search::first]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.first_loop.body
  (w : Array Bool 200#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Bool 200#usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize) × Std.Usize) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let b ← Array.index_usize w x
    if b
    then
      if count < t
      then
        let a ← Array.update out x true
        let count1 ← count + 1#usize
        ok (cont (iter1, a, count1))
      else ok (cont (iter1, out, count))
    else ok (cont (iter1, out, count))

/-- [quorum_lock::search::first]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.first_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Bool 200#usize)
  (t : Std.Usize) (out : Array Bool 200#usize) (count : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, out1, count1) => search.first_loop.body w t iter1 out1 count1)
    (iter, out, count)

/-- [quorum_lock::search::first]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.first
  (w : Array Bool 200#usize) (n : Std.Usize) (t : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  let out := Array.repeat 200#usize false
  search.first_loop { start := 0#usize, «end» := n } w t out 0#usize

/-- [quorum_lock::search::finish]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.finish_loop.body
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (iter : core.ops.range.Range Std.Usize) (rest : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize)) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some x =>
    let b ← Array.index_usize w x
    let b1 : Bool ←
      if b
      then do
           let b2 ← search.accuses rej w x
           ok (¬ b2)
      else ok false
    let a ← Array.update rest x b1
    ok (cont (iter1, a))

/-- [quorum_lock::search::finish]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.finish_loop
  (iter : core.ops.range.Range Std.Usize) (rej : Slice (Array Bool 200#usize))
  (w : Array Bool 200#usize) (rest : Array Bool 200#usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, rest1) => search.finish_loop.body rej w iter1 rest1)
    (iter, rest)

/-- [quorum_lock::search::finish]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.finish
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) (sets : alloc.vec.Vec (Array Bool 200#usize)) :
  Result (alloc.vec.Vec (Array Bool 200#usize))
  := do
  let rest := Array.repeat 200#usize false
  let i := Slice.len rej
  let rest1 ← search.finish_loop { start := 0#usize, «end» := i } rej w rest
  let i1 := Slice.len rej
  let i2 ← search.size rest1 i1
  if i2 >= t
  then
    let i3 := Slice.len rej
    let a ← search.first rest1 i3 t
    alloc.vec.Vec.push sets a
  else ok sets

/-- [quorum_lock::search::rejecters]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.rejecters_loop.body
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize)) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let b ← Array.index_usize w x
    let b1 : Bool ←
      if b
      then do
           let a ← Slice.index_usize rej x
           Array.index_usize a u
      else ok false
    let a ← Array.update out x b1
    ok (cont (iter1, a))

/-- [quorum_lock::search::rejecters]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.rejecters_loop
  (iter : core.ops.range.Range Std.Usize) (rej : Slice (Array Bool 200#usize))
  (w : Array Bool 200#usize) (u : Std.Usize) (out : Array Bool 200#usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, out1) => search.rejecters_loop.body rej w u iter1 out1)
    (iter, out)

/-- [quorum_lock::search::rejecters]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.rejecters
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (u : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  let out := Array.repeat 200#usize false
  let i := Slice.len rej
  search.rejecters_loop { start := 0#usize, «end» := i } rej w u out

/-- [quorum_lock::search::suspect]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.suspect
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (all : Std.Usize) (t : Std.Usize) (rho : Std.Usize) (u : Std.Usize) :
  Result Bool
  := do
  if all >= t
  then
    let b ← Array.index_usize w u
    if b
    then
      let a ← search.rejecters rej w u
      let i := Slice.len rej
      let i1 ← search.size a i
      ok (i1 >= rho)
    else ok false
  else ok false

/-- [quorum_lock::search::next_suspect]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.next_suspect_loop.body
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) (rho : Std.Usize) (all : Std.Usize) (u : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len rej
  if u < i
  then
    let b ← search.suspect rej w all t rho u
    if b
    then ok (done u)
    else let u1 ← u + 1#usize
         ok (cont u1)
  else ok (done u)

/-- [quorum_lock::search::next_suspect]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.next_suspect_loop
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) (rho : Std.Usize) (all : Std.Usize) (u : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun u1 => search.next_suspect_loop.body rej w t rho all u1)
    u

/-- [quorum_lock::search::next_suspect]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.next_suspect
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) (rho : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len rej
  let all ← search.size w i
  search.next_suspect_loop rej w t rho all 0#usize

/-- [quorum_lock::search::conflicts]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.conflicts_loop.body
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize)) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let b ← Array.index_usize w x
    let (iter2, b1) ←
      if b
      then
        do
        let a ← Slice.index_usize rej x
        let b2 ← Array.index_usize a u
        let b3 : Bool ←
          if b2
          then ok true
          else do
               let a1 ← Slice.index_usize rej u
               Array.index_usize a1 x
        ok (iter1, b3)
      else ok (iter1, false)
    let a ← Array.update out x b1
    ok (cont (iter2, a))

/-- [quorum_lock::search::conflicts]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.conflicts_loop
  (iter : core.ops.range.Range Std.Usize) (rej : Slice (Array Bool 200#usize))
  (w : Array Bool 200#usize) (u : Std.Usize) (out : Array Bool 200#usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, out1) => search.conflicts_loop.body rej w u iter1 out1)
    (iter, out)

/-- [quorum_lock::search::conflicts]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.conflicts
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (u : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  let out := Array.repeat 200#usize false
  let i := Slice.len rej
  search.conflicts_loop { start := 0#usize, «end» := i } rej w u out

/-- [quorum_lock::search::removable]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.removable
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (all : Std.Usize) (t : Std.Usize) (u : Std.Usize) :
  Result Bool
  := do
  if all >= t
  then
    let b ← Array.index_usize w u
    if b
    then
      let a ← Slice.index_usize rej u
      let b1 ← Array.index_usize a u
      if b1
      then ok true
      else
        let a1 ← search.conflicts rej w u
        let i := Slice.len rej
        let i1 ← search.size a1 i
        let i2 ← t + i1
        ok (all < i2)
    else ok false
  else ok false

/-- [quorum_lock::search::next_removable]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.next_removable_loop.body
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) (all : Std.Usize) (u : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len rej
  if u < i
  then
    let b ← search.removable rej w all t u
    if b
    then ok (done u)
    else let u1 ← u + 1#usize
         ok (cont u1)
  else ok (done u)

/-- [quorum_lock::search::next_removable]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.next_removable_loop
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) (all : Std.Usize) (u : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun u1 => search.next_removable_loop.body rej w t all u1)
    u

/-- [quorum_lock::search::next_removable]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.next_removable
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len rej
  let all ← search.size w i
  search.next_removable_loop rej w t all 0#usize

/-- [quorum_lock::search::trim]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.trim_loop.body
  (rej : Slice (Array Bool 200#usize)) (t : Std.Usize)
  (w : Array Bool 200#usize) (u : Std.Usize) :
  Result (ControlFlow ((Array Bool 200#usize) × Std.Usize) (Array Bool
    200#usize))
  := do
  let i := Slice.len rej
  if u < i
  then
    let w1 ← Array.update w u false
    let u1 ← search.next_removable rej w1 t
    ok (cont (w1, u1))
  else ok (done w)

/-- [quorum_lock::search::trim]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.trim_loop
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) (u : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (w1, u1) => search.trim_loop.body rej t w1 u1)
    (w, u)

/-- [quorum_lock::search::trim]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.trim
  (rej : Slice (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (t : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  let u ← search.next_removable rej w t
  search.trim_loop rej w t u

/-- [quorum_lock::search::without]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.without_loop.body
  (w : Array Bool 200#usize) (v : Array Bool 200#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize)) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let b ← Array.index_usize w x
    let b1 : Bool ←
      if b
      then do
           let b2 ← Array.index_usize v x
           ok (¬ b2)
      else ok false
    let a ← Array.update out x b1
    ok (cont (iter1, a))

/-- [quorum_lock::search::without]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.without_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Bool 200#usize)
  (v : Array Bool 200#usize) (out : Array Bool 200#usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, out1) => search.without_loop.body w v iter1 out1)
    (iter, out)

/-- [quorum_lock::search::without]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.without
  (w : Array Bool 200#usize) (v : Array Bool 200#usize) (n : Std.Usize) :
  Result (Array Bool 200#usize)
  := do
  let out := Array.repeat 200#usize false
  search.without_loop { start := 0#usize, «end» := n } w v out

/-- [quorum_lock::search::plan]: loop body 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.search.plan_loop.body
  (rej : Slice (Array Bool 200#usize)) (t : Std.Usize) (rho : Std.Usize)
  (sets : alloc.vec.Vec (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (u : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Bool 200#usize)) × (Array Bool
    200#usize) × Std.Usize) ((alloc.vec.Vec (Array Bool 200#usize)) × (Array
    Bool 200#usize)))
  := do
  let i := Slice.len rej
  if u < i
  then
    let a ← search.conflicts rej w u
    let i1 := Slice.len rej
    let a1 ← search.without w a i1
    let if_honest ← search.trim rej a1 t
    let sets1 ← search.finish rej if_honest t sets
    let w1 ← Array.update w u false
    let w2 ← search.trim rej w1 t
    let u1 ← search.next_suspect rej w2 t rho
    ok (cont (sets1, w2, u1))
  else ok (done (sets, w))

/-- [quorum_lock::search::plan]: loop 0:
    Source: 'quorum-lock/src/search.rs' -/
@[rust_loop]
def _root_.quorum_lock.search.plan_loop
  (rej : Slice (Array Bool 200#usize)) (t : Std.Usize) (rho : Std.Usize)
  (sets : alloc.vec.Vec (Array Bool 200#usize)) (w : Array Bool 200#usize)
  (u : Std.Usize) :
  Result ((alloc.vec.Vec (Array Bool 200#usize)) × (Array Bool 200#usize))
  := do
  loop
    (fun (sets1, w1, u1) => search.plan_loop.body rej t rho sets1 w1 u1)
    (sets, w, u)

/-- [quorum_lock::search::plan]:
    Source: 'quorum-lock/src/search.rs' -/
def _root_.quorum_lock.search.plan
  (rej : Slice (Array Bool 200#usize)) (w0 : Array Bool 200#usize)
  (t : Std.Usize) (rho : Std.Usize) :
  Result (alloc.vec.Vec (Array Bool 200#usize))
  := do
  let w ← search.trim rej w0 t
  let u ← search.next_suspect rej w t rho
  let (sets, w1) ←
    search.plan_loop rej t rho (alloc.vec.Vec.new (Array Bool 200#usize)) w u
  search.finish rej w1 t sets

/-- [quorum_lock::open::search]: loop body 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.search_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote)) (iter : core.ops.range.Range Std.Usize)
  (rej : alloc.vec.Vec (Array Bool 200#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Bool 200#usize))) (alloc.vec.Vec (Array Bool 200#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rej)
  | some i5 =>
    let a ←
      open.rejected_by
        { n := i, f := i1, terms := i2, tag := i3, payload := i4 } digest votes
        i5
    let rej1 ← alloc.vec.Vec.push rej a
    ok (cont (iter1, rej1))

/-- [quorum_lock::open::search]: loop 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.search_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (digest : Array Std.U8 48#usize) (votes : Slice (Option vote.Vote))
  (rej : alloc.vec.Vec (Array Bool 200#usize)) :
  Result (alloc.vec.Vec (Array Bool 200#usize))
  := do
  loop
    (fun (iter1, rej1) => open.search_loop0.body i i1 i2 i3 i4 digest votes
      iter1 rej1)
    (iter, rej)

/-- [quorum_lock::open::search]: loop body 1:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.search_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote))
  (sets : alloc.vec.Vec (Array Bool 200#usize))
  (kept : Option (alloc.vec.Vec (Array Std.U32 9#usize))) (k : Std.Usize) :
  Result (ControlFlow ((Option (alloc.vec.Vec (Array Std.U32 9#usize))) ×
    Std.Usize) ((Option (alloc.vec.Vec (Array Std.U32 9#usize))) × Std.Usize))
  := do
  let i5 := alloc.vec.Vec.len sets
  if k < i5
  then
    let b := core.option.Option.is_none kept
    if b
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Bool
          200#usize)) sets k
      let kept1 ←
        open.test { n := i, f := i1, terms := i2, tag := i3, payload := i4 }
          digest votes a
      let k1 ← k + 1#usize
      ok (cont (kept1, k1))
    else ok (done (kept, k))
  else ok (done (kept, k))

/-- [quorum_lock::open::search]: loop 1:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.search_loop1
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote))
  (kept : Option (alloc.vec.Vec (Array Std.U32 9#usize)))
  (sets : alloc.vec.Vec (Array Bool 200#usize)) (k : Std.Usize) :
  Result ((Option (alloc.vec.Vec (Array Std.U32 9#usize))) × Std.Usize)
  := do
  loop
    (fun (kept1, k1) => open.search_loop1.body i i1 i2 i3 i4 digest votes sets
      kept1 k1)
    (kept, k)

/-- [quorum_lock::open::search]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.search
  (p : Params) (digest : Array Std.U8 48#usize)
  (votes : Slice (Option vote.Vote)) (voters : Array Bool 200#usize) :
  Result ((Option (alloc.vec.Vec (Array Std.U32 9#usize))) × Std.Usize)
  := do
  let i ← Params.t p
  let a ← search.first voters p.n i
  let kept ← open.test p digest votes a
  let b := core.option.Option.is_some kept
  if b
  then ok (kept, 1#usize)
  else
    let rej := alloc.vec.Vec.with_capacity (Array Bool 200#usize) p.n
    let rej1 ←
      open.search_loop0 { start := 0#usize, «end» := p.n } p.n p.f p.terms
        p.tag p.payload digest votes rej
    let s := alloc.vec.Vec.deref rej1
    let i1 ← Params.t p
    let i2 ← p.f / 2#usize
    let i3 ← i2 + 1#usize
    let sets ← search.plan s voters i1 i3
    let (kept1, k) ←
      open.search_loop1 p.n p.f p.terms p.tag p.payload digest votes kept sets
        0#usize
    let i4 ← k + 1#usize
    ok (kept1, i4)

/-- [quorum_lock::vote::xor]: loop body 0:
    Source: 'quorum-lock/src/vote.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.vote.xor_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some k =>
    let i ← Slice.index_usize b k
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) a
        k
    let i2 ← lift (i1 ^^^ i)
    let a1 := index_mut_back i2
    ok (cont (iter1, a1))

/-- [quorum_lock::vote::xor]: loop 0:
    Source: 'quorum-lock/src/vote.rs' -/
@[rust_loop]
def _root_.quorum_lock.vote.xor_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U8)
  (b : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, a1) => vote.xor_loop.body b iter1 a1)
    (iter, a)

/-- [quorum_lock::vote::xor]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.xor
  (a : alloc.vec.Vec Std.U8) (b : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len b
  vote.xor_loop { start := 0#usize, «end» := i } a b

/-- [quorum_lock::vote::{quorum_lock::vote::Vote}::decrypt]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.decrypt
  (self : vote.Vote) (digest : Array Std.U8 48#usize) (i : Std.Usize)
  (keys : Slice (Array Std.U32 9#usize)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← vote.Vote.passes self digest i keys
  if b
  then
    let i1 := Slice.len keys
    let i2 ← field.point i
    let key ← field.eval keys 0#usize 1#usize i1 i2
    let i3 ← lift (UScalar.cast .U8 i)
    let i4 ← i3 + 1#u8
    let i5 := alloc.vec.Vec.len self.ciphertext
    let v ← hash.pad digest self.salt i4 key i5
    let s := alloc.vec.Vec.deref self.ciphertext
    let v1 ← vote.xor v s
    ok (some v1)
  else ok none

/-- [quorum_lock::open::decrypt]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.decrypt
  (vote1 : Option vote.Vote) (digest : Array Std.U8 48#usize) (i : Std.Usize)
  (keys : Slice (Array Std.U32 9#usize)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  match vote1 with
  | none => ok none
  | some vote2 => vote.Vote.decrypt vote2 digest i keys

/-- [quorum_lock::vote::{quorum_lock::vote::Vote}::decode]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.decode
  (p : Params) (bytes : Slice Std.U8) :
  Result (core.result.Result vote.Vote Abort)
  := do
  let i := Slice.len bytes
  let i1 ← Params.vote_len p
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← p.f + 1#usize
    let o ← field.decode bytes 40#usize i2
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some row =>
      let salt := Array.repeat 16#usize 0#u8
      let check := Array.repeat 24#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := 16#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut check)
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 16#usize, «end» := 40#usize }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let i3 ← p.f + 1#usize
      let i4 ← field.BYTES * i3
      let tags_at ← 40#usize + i4
      let i5 ← p.tag * p.n
      let cipher_at ← tags_at + i5
      let salt1 := to_slice_mut_back s2
      let check1 := to_slice_mut_back1 s5
      let s6 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := tags_at, «end» := cipher_at }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
      let s7 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
          { start := cipher_at }
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
      ok (core.result.Result.Ok
        { salt := salt1, check := check1, row, tags := v, ciphertext := v1 })

/-- [quorum_lock::open::open]: loop body 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.open_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (sent : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (votes : alloc.vec.Vec (Option vote.Vote)) (voters : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option vote.Vote)) × (Array Bool 200#usize)) ((alloc.vec.Vec (Option
    vote.Vote)) × (Array Bool 200#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (votes, voters))
  | some i5 =>
    let v ← Slice.index_usize sent i5
    let s := alloc.vec.Vec.deref v
    let r ←
      vote.Vote.decode
        { n := i, f := i1, terms := i2, tag := i3, payload := i4 } s
    let vote1 ← core.result.Result.ok r
    let b := core.option.Option.is_some vote1
    let a ← Array.update voters i5 b
    let votes1 ← alloc.vec.Vec.push votes vote1
    ok (cont (iter1, votes1, a))

/-- [quorum_lock::open::open]: loop 0:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.open_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (sent : Slice (alloc.vec.Vec Std.U8))
  (votes : alloc.vec.Vec (Option vote.Vote)) (voters : Array Bool 200#usize) :
  Result ((alloc.vec.Vec (Option vote.Vote)) × (Array Bool 200#usize))
  := do
  loop
    (fun (iter1, votes1, voters1) => open.open_loop0.body i i1 i2 i3 i4 sent
      iter1 votes1 voters1)
    (iter, votes, voters)

/-- [quorum_lock::open::open]: loop body 1:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.open.open_loop1.body
  (votes : alloc.vec.Vec (Option vote.Vote)) (digest : Array Std.U8 48#usize)
  (keys : alloc.vec.Vec (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize)
  (payloads : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done payloads)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        vote.Vote)) votes i
    let s := alloc.vec.Vec.deref keys
    let o2 ← open.decrypt o1 digest i s
    let payloads1 ← alloc.vec.Vec.push payloads o2
    ok (cont (iter1, payloads1))

/-- [quorum_lock::open::open]: loop 1:
    Source: 'quorum-lock/src/open.rs' -/
@[rust_loop]
def _root_.quorum_lock.open.open_loop1
  (iter : core.ops.range.Range Std.Usize)
  (votes : alloc.vec.Vec (Option vote.Vote)) (digest : Array Std.U8 48#usize)
  (keys : alloc.vec.Vec (Array Std.U32 9#usize))
  (payloads : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, payloads1) => open.open_loop1.body votes digest keys iter1
      payloads1)
    (iter, payloads)

/-- [quorum_lock::open::open]:
    Source: 'quorum-lock/src/open.rs' -/
def _root_.quorum_lock.open.open
  (p : Params) («instance» : Array Std.U8 32#usize) (message : Slice Std.U8)
  (sent : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result open.Opened Abort)
  := do
  let i := Slice.len sent
  if i != p.n
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let votes := alloc.vec.Vec.with_capacity (Option vote.Vote) p.n
    let voters := Array.repeat 200#usize false
    let (votes1, voters1) ←
      open.open_loop0 { start := 0#usize, «end» := p.n } p.n p.f p.terms 
        p.tag p.payload sent votes voters
    let i1 ← search.size voters1 p.n
    let i2 ← Params.t p
    if i1 < i2
    then ok (core.result.Result.Err Abort.Closed)
    else
      let digest ← hash.digest «instance» message
      let s := alloc.vec.Vec.deref votes1
      let (kept, tests) ← open.search p digest s voters1
      match kept with
      | none => ok (core.result.Result.Err Abort.Closed)
      | some keys =>
        let payloads :=
          alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec Std.U8)) p.n
        let payloads1 ←
          open.open_loop1 { start := 0#usize, «end» := p.n } votes1 digest keys
            payloads
        ok (core.result.Result.Ok { keys, payloads := payloads1, tests })

/-- [quorum_lock::share::{impl core::ops::drop::Drop for quorum_lock::share::Share}::drop]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.Share.Insts.CoreOpsDropDrop.drop
  (self : share.Share) : Result share.Share := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.rows
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.columns
  ok { self with rows := v, columns := v1 }

/-- Trait implementation: [quorum_lock::share::{impl core::ops::drop::Drop for quorum_lock::share::Share}]
    Source: 'quorum-lock/src/share.rs' -/
@[reducible]
def _root_.quorum_lock.share.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop share.Share := {
  drop := share.Share.Insts.CoreOpsDropDrop.drop
}

/-- [quorum_lock::share::erased]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.erased_loop.body
  (seed : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (all : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i ← Array.index_usize seed k
    let all1 ← lift (all ||| i)
    ok (cont (iter1, all1))

/-- [quorum_lock::share::erased]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.erased_loop
  (iter : core.ops.range.Range Std.Usize) (seed : Array Std.U8 32#usize)
  (all : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, all1) => share.erased_loop.body seed iter1 all1)
    (iter, all)

/-- [quorum_lock::share::erased]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.erased (seed : Array Std.U8 32#usize) : Result Bool := do
  let all ← share.erased_loop { start := 0#usize, «end» := 32#usize } seed 0#u8
  ct.open core.core.marker.CopyBool (all = 0#u8)

/-- [quorum_lock::share::rows_at]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.rows_at_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (c : Slice (Array Std.U32 9#usize)) (x : Std.U32)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some m =>
    let i5 ← m / width
    let i6 ←
      Params.t { n := i, f := i1, terms := i2, tag := i3, payload := i4 }
    let i7 ← i5 * i6
    let i8 ← i7 * width
    let i9 ← m % width
    let i10 ← i8 + i9
    let i11 ←
      Params.t { n := i, f := i1, terms := i2, tag := i3, payload := i4 }
    let a ← field.eval c i10 width i11 x
    let rows1 ← alloc.vec.Vec.push rows a
    ok (cont (iter1, rows1))

/-- [quorum_lock::share::rows_at]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.rows_at_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (c : Slice (Array Std.U32 9#usize)) (x : Std.U32) (width : Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, rows1) => share.rows_at_loop.body i i1 i2 i3 i4 c x width
      iter1 rows1)
    (iter, rows)

/-- [quorum_lock::share::rows_at]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.rows_at
  (p : Params) (c : Slice (Array Std.U32 9#usize)) (x : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let width ← p.f + 1#usize
  let i ← p.terms + 1#usize
  let i1 ← i * width
  let rows := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i1
  let i2 ← p.terms + 1#usize
  let i3 ← i2 * width
  share.rows_at_loop { start := 0#usize, «end» := i3 } p.n p.f p.terms 
    p.tag p.payload c x width rows

/-- [quorum_lock::share::columns_at]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.columns_at_loop.body
  (c : Slice (Array Std.U32 9#usize)) (y : Std.U32) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some m =>
    let i ← m * width
    let a ← field.eval c i 1#usize width y
    let columns1 ← alloc.vec.Vec.push columns a
    ok (cont (iter1, columns1))

/-- [quorum_lock::share::columns_at]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.columns_at_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice (Array Std.U32 9#usize))
  (y : Std.U32) (width : Std.Usize)
  (columns : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, columns1) => share.columns_at_loop.body c y width iter1
      columns1)
    (iter, columns)

/-- [quorum_lock::share::columns_at]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.columns_at
  (p : Params) (c : Slice (Array Std.U32 9#usize)) (y : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let width ← p.f + 1#usize
  let i ← p.terms + 1#usize
  let i1 ← Params.t p
  let i2 ← i * i1
  let columns := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i2
  let i3 ← p.terms + 1#usize
  let i4 ← Params.t p
  let i5 ← i3 * i4
  share.columns_at_loop { start := 0#usize, «end» := i5 } c y width columns

/-- [quorum_lock::share::deal]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.deal_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) («instance» : Array Std.U8 32#usize)
  (c : alloc.vec.Vec (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (shares : alloc.vec.Vec share.Share)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    share.Share)) (alloc.vec.Vec share.Share))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some index =>
    let s := alloc.vec.Vec.deref c
    let i5 ← field.point index
    let rows ←
      share.rows_at { n := i, f := i1, terms := i2, tag := i3, payload := i4 }
        s i5
    let s1 := alloc.vec.Vec.deref c
    let i6 ← field.point index
    let columns ←
      share.columns_at
        { n := i, f := i1, terms := i2, tag := i3, payload := i4 } s1 i6
    let shares1 ←
      alloc.vec.Vec.push shares
        ({
           params := { n := i, f := i1, terms := i2, tag := i3, payload := i4 },
           «instance»,
           index,
           rows,
           columns
         } : share.Share)
    ok (cont (iter1, shares1))

/-- [quorum_lock::share::deal]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.deal_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  («instance» : Array Std.U8 32#usize)
  (c : alloc.vec.Vec (Array Std.U32 9#usize))
  (shares : alloc.vec.Vec share.Share) :
  Result (alloc.vec.Vec share.Share)
  := do
  loop
    (fun (iter1, shares1) => share.deal_loop.body i i1 i2 i3 i4 «instance» c
      iter1 shares1)
    (iter, shares)

/-- [quorum_lock::share::deal]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.deal
  (p : Params) («instance» : Array Std.U8 32#usize)
  (seed : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec share.Share)
  := do
  let i ← p.terms + 1#usize
  let i1 ← Params.t p
  let i2 ← i * i1
  let i3 ← p.f + 1#usize
  let i4 ← i2 * i3
  let c ← hash.coefficients seed «instance» i4
  let shares := alloc.vec.Vec.with_capacity share.Share p.n
  let shares1 ←
    share.deal_loop { start := 0#usize, «end» := p.n } p.n p.f p.terms 
      p.tag p.payload «instance» c shares
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) c
  ok shares1

/-- [quorum_lock::share::mix_one]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.mix_one_loop.body
  (polys : Slice (Array Std.U32 9#usize)) (len : Std.Usize) (m : Std.Usize)
  (alpha : Array (Array Std.U32 9#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← k + 1#usize
    let i1 ← i * len
    let i2 ← i1 + m
    let a ← Slice.index_usize polys i2
    let a1 ← Array.index_usize alpha k
    let sum1 ← field.mul_add a a1 sum
    ok (cont (iter1, sum1))

/-- [quorum_lock::share::mix_one]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.mix_one_loop
  (iter : core.ops.range.Range Std.Usize)
  (polys : Slice (Array Std.U32 9#usize)) (len : Std.Usize) (m : Std.Usize)
  (alpha : Array (Array Std.U32 9#usize) 5#usize) (sum : Array Std.U32 9#usize)
  :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, sum1) => share.mix_one_loop.body polys len m alpha iter1 sum1)
    (iter, sum)

/-- [quorum_lock::share::mix_one]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.mix_one
  (polys : Slice (Array Std.U32 9#usize)) (len : Std.Usize) (m : Std.Usize)
  (alpha : Array (Array Std.U32 9#usize) 5#usize) (terms : Std.Usize) :
  Result (Array Std.U32 9#usize)
  := do
  let sum ← Slice.index_usize polys m
  share.mix_one_loop { start := 0#usize, «end» := terms } polys len m alpha sum

/-- [quorum_lock::share::mix]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.mix_loop.body
  (polys : Slice (Array Std.U32 9#usize)) (len : Std.Usize)
  (alpha : Array (Array Std.U32 9#usize) 5#usize) (terms : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ← share.mix_one polys len m alpha terms
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [quorum_lock::share::mix]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.mix_loop
  (iter : core.ops.range.Range Std.Usize)
  (polys : Slice (Array Std.U32 9#usize)) (len : Std.Usize)
  (alpha : Array (Array Std.U32 9#usize) 5#usize) (terms : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, out1) => share.mix_loop.body polys len alpha terms iter1 out1)
    (iter, out)

/-- [quorum_lock::share::mix]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.mix
  (polys : Slice (Array Std.U32 9#usize)) (len : Std.Usize)
  (alpha : Array (Array Std.U32 9#usize) 5#usize) (terms : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) len
  share.mix_loop { start := 0#usize, «end» := len } polys len alpha terms out

/-- [quorum_lock::share::{quorum_lock::share::Share}::vote]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.Share.vote_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U8) (digest : Array Std.U8 48#usize)
  (column : alloc.vec.Vec (Array Std.U32 9#usize))
  (salt : Array Std.U8 16#usize) (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some j =>
    let s := alloc.vec.Vec.deref column
    let i6 ←
      Params.t { n := i, f := i1, terms := i2, tag := i3, payload := i4 }
    let i7 ← field.point j
    let value ← field.eval s 0#usize 1#usize i6 i7
    let i8 ← lift (UScalar.cast .U8 j)
    let i9 ← i8 + 1#u8
    let v ← hash.tag digest salt i5 i9 value i3
    let s1 := alloc.vec.Vec.deref v
    let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s1
    ok (cont (iter1, tags1))

/-- [quorum_lock::share::{quorum_lock::share::Share}::vote]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.Share.vote_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8)
  (digest : Array Std.U8 48#usize)
  (column : alloc.vec.Vec (Array Std.U32 9#usize))
  (salt : Array Std.U8 16#usize) (tags : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, tags1) => share.Share.vote_loop.body i i1 i2 i3 i4 i5 digest
      column salt iter1 tags1)
    (iter, tags)

/-- [quorum_lock::share::{quorum_lock::share::Share}::vote]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.Share.vote
  (self : share.Share) (message : Slice Std.U8) (payload : Slice Std.U8)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result vote.Vote Abort)
  := do
  let i := Slice.len payload
  if i != self.params.payload
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let b ← share.erased seed
    if b
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i1 ← lift (UScalar.cast .U8 self.index)
      let i2 ← i1 + 1#u8
      let digest ← hash.digest self.instance message
      let alpha ← hash.multipliers digest
      let s := alloc.vec.Vec.deref self.rows
      let i3 ← self.params.f + 1#usize
      let row ← share.mix s i3 alpha self.params.terms
      let s1 := alloc.vec.Vec.deref self.columns
      let i4 ← Params.t self.params
      let column ← share.mix s1 i4 alpha self.params.terms
      let salt ← hash.salt seed i2 digest payload
      let i5 ← self.params.tag * self.params.n
      let tags := alloc.vec.Vec.with_capacity Std.U8 i5
      let tags1 ←
        share.Share.vote_loop { start := 0#usize, «end» := self.params.n }
          self.params.n self.params.f self.params.terms self.params.tag
          self.params.payload i2 digest column salt tags
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 9#usize)) column 0#usize
      let check ← hash.check digest salt i2 a
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 9#usize)) column 0#usize
      let v ← hash.pad digest salt i2 a1 self.params.payload
      let ciphertext ← vote.xor v payload
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
          column
      ok (core.result.Result.Ok
        { salt, check, row, tags := tags1, ciphertext })

/-- [quorum_lock::vote::{quorum_lock::vote::Vote}::encode]: loop body 0:
    Source: 'quorum-lock/src/vote.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.vote.Vote.encode_loop.body
  (v : alloc.vec.Vec (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        9#usize)) v e
    let out1 ← field.encode a out
    ok (cont (iter1, out1))

/-- [quorum_lock::vote::{quorum_lock::vote::Vote}::encode]: loop 0:
    Source: 'quorum-lock/src/vote.rs' -/
@[rust_loop]
def _root_.quorum_lock.vote.Vote.encode_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 9#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => vote.Vote.encode_loop.body v iter1 out1)
    (iter, out)

/-- [quorum_lock::vote::{quorum_lock::vote::Vote}::encode]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.encode (self : vote.Vote) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.salt)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.check)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i := alloc.vec.Vec.len self.row
  let out2 ←
    vote.Vote.encode_loop { start := 0#usize, «end» := i } self.row out1
  let s2 := alloc.vec.Vec.deref self.tags
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 := alloc.vec.Vec.deref self.ciphertext
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3

/-- [quorum_lock::share::{quorum_lock::share::Share}::lock]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.Share.lock
  (self : share.Share) (message : Slice Std.U8) (payload : Slice Std.U8)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← share.Share.vote self message payload seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← vote.Vote.encode val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [quorum_lock::share::{quorum_lock::share::Share}::store]: loop body 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.Share.store_loop0.body
  (v : alloc.vec.Vec (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        9#usize)) v m
    let out1 ← field.encode a out
    ok (cont (iter1, out1))

/-- [quorum_lock::share::{quorum_lock::share::Share}::store]: loop 0:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.Share.store_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 9#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => share.Share.store_loop0.body v iter1 out1)
    (iter, out)

/-- [quorum_lock::share::{quorum_lock::share::Share}::store]: loop body 1:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.share.Share.store_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        9#usize)) v m
    let out1 ← field.encode a out
    ok (cont (iter1, out1))

/-- [quorum_lock::share::{quorum_lock::share::Share}::store]: loop 1:
    Source: 'quorum-lock/src/share.rs' -/
@[rust_loop]
def _root_.quorum_lock.share.Share.store_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 9#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => share.Share.store_loop1.body v iter1 out1)
    (iter, out)

/-- [quorum_lock::share::{quorum_lock::share::Share}::store]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.Share.store
  (self : share.Share) : Result (alloc.vec.Vec Std.U8) := do
  let i ← Params.share_len self.params
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := alloc.vec.Vec.len self.rows
  let out1 ←
    share.Share.store_loop0 { start := 0#usize, «end» := i1 } self.rows out
  let i2 := alloc.vec.Vec.len self.columns
  share.Share.store_loop1 { start := 0#usize, «end» := i2 } self.columns out1

/-- [quorum_lock::share::{quorum_lock::share::Share}::load]:
    Source: 'quorum-lock/src/share.rs' -/
def _root_.quorum_lock.share.Share.load
  (p : Params) («instance» : Array Std.U8 32#usize) (index : Std.Usize)
  (bytes : Slice Std.U8) :
  Result (core.result.Result share.Share Abort)
  := do
  if index >= p.n
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i := Slice.len bytes
    let i1 ← Params.share_len p
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← p.terms + 1#usize
      let i3 ← p.f + 1#usize
      let count ← i2 * i3
      let o ← field.decode bytes 0#usize count
      match o with
      | none => ok (core.result.Result.Err Abort.Malformed)
      | some rows =>
        let i4 ← field.BYTES * count
        let i5 ← p.terms + 1#usize
        let i6 ← Params.t p
        let i7 ← i5 * i6
        let o1 ← field.decode bytes i4 i7
        match o1 with
        | none =>
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
              (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) rows
          ok (core.result.Result.Err Abort.Malformed)
        | some columns =>
          ok (core.result.Result.Ok
            { params := p, «instance», index, rows, columns })

/-- [quorum_lock::vote::{impl core::clone::Clone for quorum_lock::vote::Vote}::clone]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.Insts.CoreCloneClone.clone
  (self : vote.Vote) : Result vote.Vote := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.salt
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.check
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
      core.clone.CloneU32) self.row
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.tags
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.ciphertext
  ok { salt := a, check := a1, row := v, tags := v1, ciphertext := v2 }

/-- Trait implementation: [quorum_lock::vote::{impl core::clone::Clone for quorum_lock::vote::Vote}]
    Source: 'quorum-lock/src/vote.rs' -/
@[reducible]
def _root_.quorum_lock.vote.Vote.Insts.CoreCloneClone : core.clone.Clone vote.Vote := {
  clone := vote.Vote.Insts.CoreCloneClone.clone
}

/-- [quorum_lock::vote::{impl core::fmt::Debug for quorum_lock::vote::Vote}::fmt]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.Insts.CoreFmtDebug.fmt
  (self : vote.Vote) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 16#usize core.fmt.DebugU8) self.salt
  let dyn1 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 24#usize core.fmt.DebugU8) self.check
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugVec (Array.Insts.CoreFmtDebug 9#usize
      core.fmt.DebugU32)) self.row
  let dyn3 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) self.tags
  let dyn4 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
      self.ciphertext
  core.fmt.Formatter.debug_struct_field5_finish f (Rust.toStr "Vote") (Rust.toStr "salt")
    dyn (Rust.toStr "check") dyn1 (Rust.toStr "row") dyn2 (Rust.toStr "tags") dyn3 (Rust.toStr
    "ciphertext") dyn4

/-- Trait implementation: [quorum_lock::vote::{impl core::fmt::Debug for quorum_lock::vote::Vote}]
    Source: 'quorum-lock/src/vote.rs' -/
@[reducible]
def _root_.quorum_lock.vote.Vote.Insts.CoreFmtDebug : core.fmt.Debug vote.Vote := {
  fmt := vote.Vote.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [quorum_lock::vote::{impl core::marker::StructuralPartialEq for quorum_lock::vote::Vote}]
    Source: 'quorum-lock/src/vote.rs' -/
@[reducible]
def _root_.quorum_lock.vote.Vote.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq vote.Vote := {
}

/-- [quorum_lock::vote::{impl core::cmp::PartialEq<quorum_lock::vote::Vote> for quorum_lock::vote::Vote}::eq]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.Insts.CoreCmpPartialEqVote.eq
  (self : vote.Vote) (other : vote.Vote) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.salt
      other.salt
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.check
        other.check
    if b1
    then
      let b2 ←
        alloc.vec.partial_eq.PartialEqVec.eq (Array.Insts.CoreCmpPartialEqArray
          9#usize core.cmp.PartialEqU32) self.row other.row
      if b2
      then
        let b3 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.tags
            other.tags
        if b3
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8
            self.ciphertext other.ciphertext
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [quorum_lock::vote::{impl core::cmp::PartialEq<quorum_lock::vote::Vote> for quorum_lock::vote::Vote}]
    Source: 'quorum-lock/src/vote.rs' -/
@[reducible]
impl_def vote.Vote.Insts.CoreCmpPartialEqVote : core.cmp.PartialEq vote.Vote
  vote.Vote := {
  eq := vote.Vote.Insts.CoreCmpPartialEqVote.eq
  ne := core.cmp.PartialEq.ne.trait_default
    vote.Vote.Insts.CoreCmpPartialEqVote
}

/-- [quorum_lock::vote::{impl core::cmp::Eq for quorum_lock::vote::Vote}::assert_fields_are_eq]:
    Source: 'quorum-lock/src/vote.rs' -/
def _root_.quorum_lock.vote.Vote.Insts.CoreCmpEq.assert_fields_are_eq
  (self : vote.Vote) : Result Unit := do
  ok ()

/-- Trait implementation: [quorum_lock::vote::{impl core::cmp::Eq for quorum_lock::vote::Vote}]
    Source: 'quorum-lock/src/vote.rs' -/
@[reducible]
def _root_.quorum_lock.vote.Vote.Insts.CoreCmpEq : core.cmp.Eq vote.Vote := {
  partialEqInst := vote.Vote.Insts.CoreCmpPartialEqVote
  assert_fields_are_eq := vote.Vote.Insts.CoreCmpEq.assert_fields_are_eq
}

end quorum_lock
