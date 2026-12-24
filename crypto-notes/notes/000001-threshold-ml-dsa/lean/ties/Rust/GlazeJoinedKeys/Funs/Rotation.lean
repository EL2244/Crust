-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
import Rust.Std.Extra.Isqrt
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::rotation::BITS]
    Source: 'glaze/joined/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.rotation.BITS : Std.U32 := 13#u32

/-- [glaze_joined::rotation::INNER]
    Source: 'glaze/joined/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.rotation.INNER : Std.U32 := 40#u32

/-- [glaze_joined::rotation::DOWN]
    Source: 'glaze/joined/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.rotation.DOWN : Std.U32 := 3#u32

/-- [glaze_joined::rotation::ONE]
    Source: 'glaze/joined/src/rotation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rotation.ONE : Result Std.I64 := 1#i64 <<< 48#i32

/-- [glaze_joined::rotation::LN2]
    Source: 'glaze/joined/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.rotation.LN2 : Std.I64 := 195103586505167#i64

/-- [glaze_joined::rotation::TWO_PI]
    Source: 'glaze/joined/src/rotation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rotation.TWO_PI : Std.I64 := 1768559438007110#i64

/-- [glaze_joined::rotation::seed]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.seed
  (toss1 : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let seed := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice toss1)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/rotations") s1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
  let (_, s3) ← glaze.draw.Draw.fill d s2
  ok (to_slice_mut_back s3)

/-- [glaze_joined::rotation::expand]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.expand
  (toss1 : Array Std.U8 64#usize) (party : Std.Usize) (block : Std.Usize) :
  Result glaze.rotation.Rotation
  := do
  let a ← rotation.seed toss1
  let s ← lift (Array.to_slice a)
  glaze.rotation.Rotation.expand s party block

/-- [glaze_joined::rotation::mul]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.mul (a : Std.I64) (b : Std.I64) : Result Std.I64 := do
  let i ← lift (IScalar.cast .I128 a)
  let i1 ← lift (IScalar.cast .I128 b)
  let i2 ← lift (core.num.I128.wrapping_mul i i1)
  let i3 ← 1#i128 <<< 47#i32
  let i4 ← lift (core.num.I128.wrapping_add i2 i3)
  let i5 ← i4 >>> 48#i32
  ok (IScalar.cast .I64 i5)

/-- [glaze_joined::rotation::pair]: loop body 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.pair_loop0.body
  (t2 : Std.I64) (iter : core.ops.range.Range Std.I64) (term : Std.I64)
  (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I64) × Std.I64 × Std.I64)
    Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI64 iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← 2#i64 * k
    let i1 ← i + 1#i64
    let i2 ← term / i1
    let sum1 ← lift (core.num.I64.wrapping_add sum i2)
    let term1 ← rotation.mul term t2
    ok (cont (iter1, term1, sum1))

/-- [glaze_joined::rotation::pair]: loop 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.pair_loop0
  (iter : core.ops.range.Range Std.I64) (t2 : Std.I64) (term : Std.I64)
  (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, term1, sum1) => rotation.pair_loop0.body t2 iter1 term1 sum1)
    (iter, term, sum)

/-- [glaze_joined::rotation::pair]: loop body 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.pair_loop1.body
  (a2 : Std.I64) (iter : core.ops.range.Range Std.I64) (c : Std.I64)
  (s : Std.I64) (tc : Std.I64) (ts : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I64) × Std.I64 × Std.I64 ×
    Std.I64 × Std.I64) (Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI64 iter
  match o with
  | none => ok (done (c, s))
  | some k =>
    let i ← rotation.mul tc a2
    let i1 ← core.num.I64.wrapping_neg i
    let i2 ← 2#i64 * k
    let i3 ← i2 - 1#i64
    let i4 ← 2#i64 * k
    let i5 ← i3 * i4
    let tc1 ← i1 / i5
    let i6 ← rotation.mul ts a2
    let i7 ← core.num.I64.wrapping_neg i6
    let i8 ← 2#i64 * k
    let i9 ← 2#i64 * k
    let i10 ← i9 + 1#i64
    let i11 ← i8 * i10
    let ts1 ← i7 / i11
    let c1 ← lift (core.num.I64.wrapping_add c tc1)
    let s1 ← lift (core.num.I64.wrapping_add s ts1)
    ok (cont (iter1, c1, s1, tc1, ts1))

/-- [glaze_joined::rotation::pair]: loop 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.pair_loop1
  (iter : core.ops.range.Range Std.I64) (a2 : Std.I64) (c : Std.I64)
  (s : Std.I64) (tc : Std.I64) (ts : Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, c1, s1, tc1, ts1) => rotation.pair_loop1.body a2 iter1 c1 s1
      tc1 ts1)
    (iter, c, s, tc, ts)

/-- [glaze_joined::rotation::pair]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.pair
  (x : Std.U64) (y : Std.U64) : Result (Array Std.I64 2#usize) := do
  let i ← lift (UScalar.cast .U128 x)
  let wide ← i + 1#u128
  let i1 ← lift (core.num.U128.leading_zeros wide)
  let lead ← 127#u32 - i1
  let i2 ← wide <<< 48#i32
  let i3 ← i2 >>> lead
  let m ← lift (UScalar.hcast .I64 i3)
  let i4 ← rotation.ONE
  let i5 ← m - i4
  let i6 ← lift (IScalar.hcast .U128 i5)
  let i7 ← i6 <<< 48#i32
  let i8 ← rotation.ONE
  let i9 ← m + i8
  let i10 ← lift (IScalar.hcast .U128 i9)
  let i11 ← i7 / i10
  let t ← lift (UScalar.hcast .I64 i11)
  let t2 ← rotation.mul t t
  let sum ← rotation.pair_loop0 { start := 0#i64, «end» := 16#i64 } t2 t 0#i64
  let i12 ← 2#i64 * sum
  let i13 ← lift (UScalar.hcast .I64 lead)
  let i14 ← i13 - 64#i64
  let i15 ← i14 * rotation.LN2
  let i16 ← i12 + i15
  let square ← (-2)#i64 * i16
  let i17 ← lift (IScalar.hcast .U128 square)
  let i18 ← i17 <<< 48#i32
  let i19 ← core.num.U128.isqrt i18
  let r ← lift (UScalar.hcast .I64 i19)
  let eighth ← y >>> 61#i32
  let i20 ← y >>> 16#i32
  let i21 ← lift (UScalar.hcast .I64 i20)
  let i22 ← rotation.ONE
  let i23 ← i22 / 8#i64
  let low ← i21 % i23
  let i24 ← eighth % 2#u64
  let low1 ←
    if i24 = 1#u64
    then do
         let i25 ← rotation.ONE
         let i26 ← i25 / 8#i64
         i26 - low
    else ok low
  let a ← rotation.mul low1 rotation.TWO_PI
  let a2 ← rotation.mul a a
  let c ← rotation.ONE
  let tc ← rotation.ONE
  let (c1, s) ←
    rotation.pair_loop1 { start := 1#i64, «end» := 9#i64 } a2 c a tc a
  let i25 ← eighth % 2#u64
  let (c2, s1) ← if i25 = 1#u64
                 then ok (s, c1)
                 else ok (c1, s)
  let i26 ← -. s1
  let i27 ← -. c2
  let i28 ← -. s1
  let i29 ← -. c2
  let i30 ← lift (UScalar.cast .Usize eighth)
  let i31 ← i30 / 2#usize
  let (c3, _) ←
    Array.index_usize
      (Array.make 4#usize [ (c2, s1), (i26, c2), (i27, i28), (s1, i29) ]) i31
  let (_, s2) ←
    Array.index_usize
      (Array.make 4#usize [ (c2, s1), (i26, c2), (i27, i28), (s1, i29) ]) i31
  let i32 ← rotation.mul r c3
  let i33 ← rotation.mul r s2
  ok (Array.make 2#usize [ i32, i33 ])

/-- [glaze_joined::rotation::reflections]: loop body 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.reflections_loop0_loop0.body
  (m : Std.Usize) (d : glaze.draw.Draw) (v : alloc.vec.Vec Std.I64) :
  Result (ControlFlow (glaze.draw.Draw × (alloc.vec.Vec Std.I64))
    (glaze.draw.Draw × (alloc.vec.Vec Std.I64)))
  := do
  let i := alloc.vec.Vec.len v
  if i < m
  then
    let (x, d1) ← glaze.draw.Draw.u64 d
    let (y, d2) ← glaze.draw.Draw.u64 d1
    let i1 ← 1#u64 <<< 28#i32
    if x >= i1
    then
      let g ← rotation.pair x y
      let i2 ← Array.index_usize g 0#usize
      let i3 ← 1#i64 <<< 19#i32
      let i4 ← i2 + i3
      let i5 ← i4 >>> 20#i32
      let v1 ← alloc.vec.Vec.push v i5
      let i6 ← Array.index_usize g 1#usize
      let i7 ← 1#i64 <<< 19#i32
      let i8 ← i6 + i7
      let i9 ← i8 >>> 20#i32
      let v2 ← alloc.vec.Vec.push v1 i9
      ok (cont (d2, v2))
    else ok (cont (d2, v))
  else ok (done (d, v))

/-- [glaze_joined::rotation::reflections]: loop 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.reflections_loop0_loop0
  (d : glaze.draw.Draw) (m : Std.Usize) (v : alloc.vec.Vec Std.I64) :
  Result (glaze.draw.Draw × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (d1, v1) => rotation.reflections_loop0_loop0.body m d1 v1)
    (d, v)

/-- [glaze_joined::rotation::reflections]: loop body 2:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.reflections_loop0_loop1.body
  (v : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (square : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done square)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let i6 ← lift (IScalar.hcast .U128 i5)
    let square1 ← square + i6
    ok (cont (iter1, square1))

/-- [glaze_joined::rotation::reflections]: loop 2:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.reflections_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (square : Std.U128)
  (v : alloc.vec.Vec Std.I64) :
  Result Std.U128
  := do
  loop
    (fun (iter1, square1) => rotation.reflections_loop0_loop1.body v iter1
      square1)
    (iter, square)

/-- [glaze_joined::rotation::reflections]: loop body 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.reflections_loop0.body
  (d : glaze.draw.Draw) (out : alloc.vec.Vec (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow (glaze.draw.Draw × (alloc.vec.Vec (alloc.vec.Vec
    Std.I64))) (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  := do
  let i := alloc.vec.Vec.len out
  if i < glaze.rotation.DIM
  then
    let i1 := alloc.vec.Vec.len out
    let m ← glaze.rotation.DIM - i1
    let i2 ← m + 1#usize
    let v := alloc.vec.Vec.with_capacity Std.I64 i2
    let (d1, v1) ← rotation.reflections_loop0_loop0 d m v
    let v2 ← alloc.vec.Vec.truncate Global v1 m
    let square ←
      rotation.reflections_loop0_loop1 { start := 0#usize, «end» := m } 0#u128
        v2
    let i3 ← 4#u128 * square
    let i4 ← lift (UScalar.cast .U128 m)
    let i5 ← i4 <<< 56#i32
    if i3 >= i5
    then
      let i6 ← 4#u128 * square
      let i7 ← core.num.U128.isqrt i6
      let i8 ← core.num.U128.div_ceil i7 2#u128
      let norm ← lift (UScalar.hcast .I64 i8)
      let i9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v2
          0#usize
      let norm1 ← if i9 >= 0#i64
                  then ok norm
                  else -. norm
      let (i10, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
          v2 0#usize
      let i11 ← i10 + norm1
      let v3 := index_mut_back i11
      let out1 ← alloc.vec.Vec.push out v3
      ok (cont (d1, out1))
    else ok (cont (d1, out))
  else ok (done out)

/-- [glaze_joined::rotation::reflections]: loop 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.reflections_loop0
  (d : glaze.draw.Draw) (out : alloc.vec.Vec (alloc.vec.Vec Std.I64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (d1, out1) => rotation.reflections_loop0.body d1 out1)
    (d, out)

/-- [glaze_joined::rotation::reflections]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.reflections
  (seed : Slice Std.U8) (party : Std.Usize) (block : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.I64))
  := do
  let i ← lift (UScalar.cast .U64 party)
  let party1 ← lift (core.num.U64.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U64 block)
  let block1 ← lift (core.num.U64.to_le_bytes i1)
  let s ← lift (Array.to_slice party1)
  let s1 ← lift (Array.to_slice block1)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ seed, s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze/rotation") s2
  let out :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.I64) glaze.rotation.DIM
  rotation.reflections_loop0 d out

/-- [glaze_joined::rotation::reflect]: loop body 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.reflect_loop0.body
  (w : Slice Std.I32) (tail : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (high : Std.I64) (low : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.I64)
    (Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Slice.index_usize tail i
    let i4 ← i3 >>> 20#i32
    let i5 ← lift (IScalar.cast .I32 i4)
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← lift (core.num.I64.wrapping_mul i2 i6)
    let high1 ← lift (core.num.I64.wrapping_add high i7)
    let i8 ← Slice.index_usize w i
    let i9 ← lift (IScalar.cast .I64 i8)
    let i10 ← Slice.index_usize tail i
    let i11 ← lift (IScalar.cast .I32 i10)
    let i12 ← lift (IScalar.cast .I64 i11)
    let i13 ← lift (i12 &&& 1048575#i64)
    let i14 ← lift (core.num.I64.wrapping_mul i9 i13)
    let low1 ← lift (core.num.I64.wrapping_add low i14)
    ok (cont (iter1, high1, low1))

/-- [glaze_joined::rotation::reflect]: loop 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.reflect_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.I32) (high : Std.I64)
  (low : Std.I64) (tail : Slice Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, high1, low1) => rotation.reflect_loop0.body w tail iter1 high1
      low1)
    (iter, high, low)

/-- [glaze_joined::rotation::reflect]: loop body 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.reflect_loop1.body
  (w : Slice Std.I32) (a : Std.I64) (b : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (tail : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tail)
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (core.num.I64.wrapping_mul b i2)
    let i4 ← 1#i64 <<< 60#i32
    let i5 ← 1#i64 <<< 19#i32
    let i6 ← i4 + i5
    let i7 ← lift (core.num.I64.wrapping_add i3 i6)
    let i8 ← lift (IScalar.hcast .U64 i7)
    let part ← i8 >>> 20#i32
    let i9 ← Slice.index_usize w i
    let i10 ← lift (IScalar.cast .I64 i9)
    let i11 ← lift (core.num.I64.wrapping_mul a i10)
    let i12 ← lift (UScalar.hcast .I64 part)
    let i13 ← lift (core.num.I64.wrapping_add i11 i12)
    let i14 ← 1#i64 <<< 40#i32
    let step ← lift (core.num.I64.wrapping_sub i13 i14)
    let i15 ← Slice.index_usize tail i
    let i16 ← lift (core.num.I64.wrapping_sub i15 step)
    let s ← Slice.update tail i i16
    ok (cont (iter1, s))

/-- [glaze_joined::rotation::reflect]: loop 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.reflect_loop1
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.I32)
  (tail : Slice Std.I64) (a : Std.I64) (b : Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, tail1) => rotation.reflect_loop1.body w a b iter1 tail1)
    (iter, tail)

/-- [glaze_joined::rotation::reflect]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.reflect
  (first : Std.I64) (w : Slice Std.I32) (square : Std.I128)
  (col : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  let ((head, tail), split_at_mut_back) ←
    core.slice.Slice.split_at_mut col 1#usize
  let i := Slice.len w
  let (tail1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64) tail
      { «end» := i }
  let i1 := Slice.len w
  let (high, low) ←
    rotation.reflect_loop0 { start := 0#usize, «end» := i1 } w 0#i64 0#i64
      tail1
  let i2 ← lift (IScalar.cast .I128 first)
  let i3 ← Slice.index_usize head 0#usize
  let i4 ← lift (IScalar.cast .I128 i3)
  let i5 ← i2 * i4
  let i6 ← lift (IScalar.cast .I128 high)
  let i7 ← i6 <<< 20#i32
  let i8 ← i5 + i7
  let i9 ← lift (IScalar.cast .I128 low)
  let dot ← i8 + i9
  let i10 ← 2#i128 * dot
  let i11 ← i10 <<< 20#i32
  let i12 ← i11 / square
  let alpha ← lift (IScalar.cast .I64 i12)
  let i13 ← alpha * first
  let i14 ← 1#i64 <<< 19#i32
  let i15 ← i13 + i14
  let i16 ← i15 >>> 20#i32
  let i17 ← Slice.index_usize head 0#usize
  let i18 ← i17 - i16
  let head1 ← Slice.update head 0#usize i18
  let i19 ← alpha >>> 20#i32
  let i20 ← lift (IScalar.cast .I32 i19)
  let a ← lift (IScalar.cast .I64 i20)
  let b ← lift (alpha &&& 1048575#i64)
  let i21 := Slice.len w
  let tail2 ←
    rotation.reflect_loop1 { start := 0#usize, «end» := i21 } w tail1 a b
  let tail3 := index_mut_back tail2
  ok (split_at_mut_back (head1, tail3))

/-- [glaze_joined::rotation::columns]: loop body 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.columns_loop0_loop0.body
  (vectors : Slice (alloc.vec.Vec Std.I64)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec Std.I32)
  (square : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32) × Std.I128) ((alloc.vec.Vec Std.I32) × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, square))
  | some i =>
    let v ← Slice.index_usize vectors t
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← rotation.DOWN - 1#u32
    let i3 ← 1#i64 <<< i2
    let i4 ← i1 + i3
    let i5 ← i4 >>> rotation.DOWN
    let i6 ← lift (IScalar.cast .I32 i5)
    let w1 ← alloc.vec.Vec.push w i6
    let i7 ← i - 1#usize
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) w1 i7
    let i9 ← lift (IScalar.cast .I128 i8)
    let i10 ← i - 1#usize
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) w1
        i10
    let i12 ← lift (IScalar.cast .I128 i11)
    let i13 ← i9 * i12
    let square1 ← square + i13
    ok (cont (iter1, w1, square1))

/-- [glaze_joined::rotation::columns]: loop 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.columns_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (vectors : Slice (alloc.vec.Vec Std.I64)) (t : Std.Usize)
  (w : alloc.vec.Vec Std.I32) (square : Std.I128) :
  Result ((alloc.vec.Vec Std.I32) × Std.I128)
  := do
  loop
    (fun (iter1, w1, square1) => rotation.columns_loop0_loop0.body vectors t
      iter1 w1 square1)
    (iter, w, square)

/-- [glaze_joined::rotation::columns]: loop body 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.columns_loop0.body
  (vectors : Slice (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize))
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 257#usize)) × (alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) ×
    Std.I128))) ((alloc.vec.Vec (Array Std.I64 257#usize)) × (alloc.vec.Vec
    (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cols, short1))
  | some t =>
    let v ← Slice.index_usize vectors t
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        0#usize
    let i1 ←
      if i >= 0#i64
      then (-1)#i64 <<< rotation.INNER
      else 1#i64 <<< rotation.INNER
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 257#usize)) cols t
    let a1 ← Array.update a t i1
    let v1 ← Slice.index_usize vectors t
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1
        0#usize
    let i3 ← rotation.DOWN - 1#u32
    let i4 ← 1#i64 <<< i3
    let i5 ← i2 + i4
    let first ← i5 >>> rotation.DOWN
    let w := alloc.vec.Vec.with_capacity Std.I32 glaze.rotation.DIM
    let i6 ← lift (IScalar.cast .I128 first)
    let i7 ← lift (IScalar.cast .I128 first)
    let square ← i6 * i7
    let i8 ← glaze.rotation.DIM - t
    let (w1, square1) ←
      rotation.columns_loop0_loop0 { start := 1#usize, «end» := i8 } vectors t
        w square
    let short2 ← alloc.vec.Vec.push short1 (first, w1, square1)
    let v2 := index_mut_back a1
    ok (cont (iter1, v2, short2))

/-- [glaze_joined::rotation::columns]: loop 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.columns_loop0
  (iter : core.ops.range.Range Std.Usize)
  (vectors : Slice (alloc.vec.Vec Std.I64))
  (cols : alloc.vec.Vec (Array Std.I64 257#usize))
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128)) :
  Result ((alloc.vec.Vec (Array Std.I64 257#usize)) × (alloc.vec.Vec (Std.I64 ×
    (alloc.vec.Vec Std.I32) × Std.I128)))
  := do
  loop
    (fun (iter1, cols1, short2) => rotation.columns_loop0.body vectors iter1
      cols1 short2)
    (iter, cols, short1)

/-- [glaze_joined::rotation::columns]: loop body 4:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.columns_loop1_loop0_loop0.body
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128))
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 257#usize))) (alloc.vec.Vec (Array Std.I64 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some j =>
    let (i, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I64 ×
        (alloc.vec.Vec Std.I32) × Std.I128)) short1 t
    let (_, v, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I64 ×
        (alloc.vec.Vec Std.I32) × Std.I128)) short1 t
    let s := alloc.vec.Vec.deref v
    let (_, _, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I64 ×
        (alloc.vec.Vec Std.I32) × Std.I128)) short1 t
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 257#usize)) cols j
    let (s1, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I64)) a
        { start := t }
    let s2 ← rotation.reflect i s i1 s1
    let a1 := index_mut_back1 s2
    let cols1 := index_mut_back a1
    ok (cont (iter1, cols1))

/-- [glaze_joined::rotation::columns]: loop 4:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.columns_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize))
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128))
  (t : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, cols1) => rotation.columns_loop1_loop0_loop0.body short1 t
      iter1 cols1)
    (iter, cols)

/-- [glaze_joined::rotation::columns]: loop body 3:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.columns_loop1_loop0.body
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128))
  (group : Std.Usize) («end» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 257#usize))) (alloc.vec.Vec (Array Std.I64 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some back =>
    let i ← «end» - 1#usize
    let t ← i - back
    let i1 ← 8#usize * group
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize t i1
    let cols1 ←
      rotation.columns_loop1_loop0_loop0 { start := i2, «end» } cols short1 t
    ok (cont (iter1, cols1))

/-- [glaze_joined::rotation::columns]: loop 3:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.columns_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize))
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128))
  (group : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, cols1) => rotation.columns_loop1_loop0.body short1 group «end»
      iter1 cols1)
    (iter, cols)

/-- [glaze_joined::rotation::columns]: loop body 2:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.columns_loop1.body
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128))
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 257#usize))) (alloc.vec.Vec (Array Std.I64 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some group =>
    let i ← 8#usize * group
    let i1 ← i + 8#usize
    let «end» ←
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize glaze.rotation.DIM i1
    let cols1 ←
      rotation.columns_loop1_loop0 { start := 0#usize, «end» } cols short1
        group «end»
    ok (cont (iter1, cols1))

/-- [glaze_joined::rotation::columns]: loop 2:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.columns_loop1
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec (Array Std.I64 257#usize))
  (short1 : alloc.vec.Vec (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128)) :
  Result (alloc.vec.Vec (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, cols1) => rotation.columns_loop1.body short1 iter1 cols1)
    (iter, cols)

/-- [glaze_joined::rotation::columns]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.columns
  (vectors : Slice (alloc.vec.Vec Std.I64)) :
  Result (alloc.vec.Vec (Array Std.I64 257#usize))
  := do
  let a := Array.repeat 257#usize 0#i64
  let cols ←
    alloc.vec.from_elem (core.clone.CloneArray 257#usize core.clone.CloneI64) a
      glaze.rotation.DIM
  let short1 :=
    alloc.vec.Vec.with_capacity (Std.I64 × (alloc.vec.Vec Std.I32) × Std.I128)
      glaze.rotation.DIM
  let (cols1, short2) ←
    rotation.columns_loop0 { start := 0#usize, «end» := glaze.rotation.DIM }
      vectors cols short1
  let i ← core.num.Usize.div_ceil glaze.rotation.DIM 8#usize
  rotation.columns_loop1 { start := 0#usize, «end» := i } cols1 short2

/-- [glaze_joined::rotation::dithered]: loop body 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.dithered_loop0_loop0.body
  (cols : Slice (Array Std.I64 257#usize)) (bits : Std.U32)
  (b : Array Std.U8 1028#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I16)) (alloc.vec.Vec Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← 4#usize * j
    let i2 ← Array.index_usize b i1
    let i3 ← 4#usize * j
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize b i4
    let i6 ← 4#usize * j
    let i7 ← i6 + 2#usize
    let i8 ← Array.index_usize b i7
    let i9 ← 4#usize * j
    let i10 ← i9 + 3#usize
    let i11 ← Array.index_usize b i10
    let word ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ i2, i5, i8, i11 ]))
    let i12 ← rotation.INNER - bits
    let i13 ← 1#u32 <<< i12
    let i14 ← i13 - 1#u32
    let i15 ← lift (word &&& i14)
    let u ← lift (UScalar.hcast .I64 i15)
    let a ← Slice.index_usize cols j
    let i16 ← Array.index_usize a i
    let i17 ← i16 + u
    let i18 ← rotation.INNER - bits
    let i19 ← i17 >>> i18
    let i20 ← i * glaze.rotation.DIM
    let i21 ← i20 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I16)
        out i21
    let i22 ← lift (IScalar.cast .I16 i19)
    let out1 := index_mut_back i22
    ok (cont (iter1, out1))

/-- [glaze_joined::rotation::dithered]: loop 1:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.dithered_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cols : Slice (Array Std.I64 257#usize)) (bits : Std.U32)
  (out : alloc.vec.Vec Std.I16) (b : Array Std.U8 1028#usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.I16)
  := do
  loop
    (fun (iter1, out1) => rotation.dithered_loop0_loop0.body cols bits b i
      iter1 out1)
    (iter, out)

/-- [glaze_joined::rotation::dithered]: loop body 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rotation.dithered_loop0.body
  (cols : Slice (Array Std.I64 257#usize)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : alloc.vec.Vec Std.I16) (b : Array Std.U8 1028#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec Std.I16) × (Array Std.U8 1028#usize)) ((alloc.vec.Vec
    Std.I16) × glaze.draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, d))
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (d1, s1) ← glaze.draw.Draw.fill d s
    let b1 := to_slice_mut_back s1
    let out1 ←
      rotation.dithered_loop0_loop0
        { start := 0#usize, «end» := glaze.rotation.DIM } cols bits out b1 i
    ok (cont (iter1, d1, out1, b1))

/-- [glaze_joined::rotation::dithered]: loop 0:
    Source: 'glaze/joined/src/rotation.rs' -/
@[rust_loop]
def _root_.glaze_joined.rotation.dithered_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cols : Slice (Array Std.I64 257#usize)) (bits : Std.U32)
  (d : glaze.draw.Draw) (out : alloc.vec.Vec Std.I16)
  (b : Array Std.U8 1028#usize) :
  Result ((alloc.vec.Vec Std.I16) × glaze.draw.Draw)
  := do
  loop
    (fun (iter1, d1, out1, b1) => rotation.dithered_loop0.body cols bits iter1
      d1 out1 b1)
    (iter, d, out, b)

/-- [glaze_joined::rotation::dithered]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.dithered
  (cols : Slice (Array Std.I64 257#usize)) (bits : Std.U32)
  (d : glaze.draw.Draw) :
  Result ((alloc.vec.Vec Std.I16) × glaze.draw.Draw)
  := do
  let i ← glaze.rotation.DIM * glaze.rotation.DIM
  let out ← alloc.vec.from_elem core.clone.CloneI16 0#i16 i
  let b := Array.repeat 1028#usize 0#u8
  rotation.dithered_loop0 { start := 0#usize, «end» := glaze.rotation.DIM }
    cols bits d out b

/-- [glaze_joined::rotation::matrix]:
    Source: 'glaze/joined/src/rotation.rs' -/
def _root_.glaze_joined.rotation.matrix
  (toss1 : Array Std.U8 64#usize) (party : Std.Usize) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.I16)
  := do
  let a ← rotation.seed toss1
  let s ← lift (Array.to_slice a)
  let v ← rotation.reflections s party block
  let s1 := alloc.vec.Vec.deref v
  let cols ← rotation.columns s1
  let i ← lift (UScalar.cast .U16 party)
  let party1 ← lift (core.num.U16.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U32 block)
  let block1 ← lift (core.num.U32.to_le_bytes i1)
  let s2 := alloc.vec.Vec.deref cols
  let s3 ← lift (Array.to_slice toss1)
  let s4 ← lift (Array.to_slice party1)
  let s5 ← lift (Array.to_slice block1)
  let s6 ← lift (Array.to_slice (Array.make 3#usize [ s3, s4, s5 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/rotation-round") s6
  let (v1, _) ← rotation.dithered s2 rotation.BITS d
  ok v1

end glaze_joined
