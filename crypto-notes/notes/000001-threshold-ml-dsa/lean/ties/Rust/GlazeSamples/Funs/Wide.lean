-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamples.Ext
import Rust.GlazeSamples.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::wide::BYTES]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.wide.BYTES : Std.Usize := 22#usize

/-- [glaze_lasting_samples::wide::number]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.number (b : Slice Std.U8) : Result moulin_mpc.ring.int192.I192 := do
  let a := Array.repeat 8#usize 0#u8
  let x := Array.repeat 3#usize a
  let (a1, index_mut_back) ← Array.index_mut_usize x 0#usize
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := 8#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a2 := to_slice_mut_back s2
  let x1 := index_mut_back a2
  let (a3, index_mut_back1) ← Array.index_mut_usize x1 1#usize
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a3)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := 8#usize, «end» := 16#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let a4 := to_slice_mut_back1 s5
  let x2 := index_mut_back1 a4
  let (a5, index_mut_back2) ← Array.index_mut_usize x2 2#usize
  let (s6, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a5
      { «end» := 6#usize }
  let s7 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := 16#usize, «end» := wide.BYTES }
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let a6 := index_mut_back3 s8
  let x3 := index_mut_back2 a6
  let a7 ← Array.index_usize x3 0#usize
  let i ← lift (core.num.U64.from_le_bytes a7)
  let a8 ← Array.index_usize x3 1#usize
  let i1 ← lift (core.num.U64.from_le_bytes a8)
  let a9 ← Array.index_usize x3 2#usize
  let i2 ← lift (core.num.U64.from_le_bytes a9)
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [glaze_lasting_samples::wide::Q2]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.wide.Q2 : Result moulin_mpc.ring.int192.I192 := do
  let i ← glaze_lasting.zq.Q
  let i1 ← moulin_core.field.P
  moulin_mpc.ring.int192.I192.mul_u64 i i1

/-- [glaze_lasting_samples::wide::RECIPROCAL]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.wide.RECIPROCAL : Std.U64 := 4923939700873696147#u64

/-- [glaze_lasting_samples::wide::OVER_P]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.wide.OVER_P : Array Std.U64 3#usize :=
  Array.make 3#usize [
    3001355065566035969#u64, 5018209272575901486#u64, 10839264083328934193#u64
    ]

/-- [glaze_lasting_samples::wide::OVER_Q]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.wide.OVER_Q : Result moulin_core.field.Fp :=
  moulin_core.field.Fp.residue 5523276209620#u64

/-- [glaze_lasting_samples::wide::STEP]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.wide.STEP : Result moulin_core.field.Fp := do
  let i ← 1#u128 <<< 88#i32
  let i1 ← moulin_core.field.P
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i % i2
  let i4 ← lift (UScalar.cast .U64 i3)
  moulin_core.field.Fp.residue i4

/-- [glaze_lasting_samples::wide::less]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.less
  (x : moulin_mpc.ring.int192.I192) (m : moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  let y ← moulin_mpc.ring.int192.I192.sub x m
  let i ← moulin_mpc.ring.int192.I192.sign y
  let i1 ← core.hint.black_box i
  moulin_mpc.ring.int192.I192.select i1 x y

/-- [glaze_lasting_samples::wide::reduce]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.reduce
  (x : moulin_mpc.ring.int192.I192) : Result moulin_mpc.ring.int192.I192 := do
  let i ← Array.index_usize x 2#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← lift (IScalar.cast .I128 i1)
  let i3 ← lift (UScalar.hcast .I128 wide.RECIPROCAL)
  let i4 ← lift (core.num.I128.wrapping_mul i2 i3)
  let i5 ← i4 >>> 110#i32
  let estimate ← lift (IScalar.cast .I64 i5)
  let i6 ← lift (core.num.I64.wrapping_sub estimate 1#i64)
  let i7 ← wide.Q2
  let i8 ← moulin_mpc.ring.int192.I192.mul_i64 i7 i6
  let i9 ← moulin_mpc.ring.int192.I192.sub x i8
  let i10 ← wide.Q2
  let i11 ← wide.less i9 i10
  let i12 ← wide.Q2
  wide.less i11 i12

/-- [glaze_lasting_samples::wide::reduce_long]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.reduce_long
  (low : moulin_mpc.ring.int192.I192) (top : Std.U64) :
  Result moulin_mpc.ring.int192.I192
  := do
  let i ← lift (UScalar.cast .U128 top)
  let i1 ← lift (UScalar.cast .U128 wide.RECIPROCAL)
  let i2 ← lift (core.num.U128.wrapping_mul i i1)
  let i3 ← i2 >>> 94#i32
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← wide.Q2
  let i6 ← moulin_mpc.ring.int192.I192.mul_u64 i5 i4
  let i7 ← moulin_mpc.ring.int192.I192.sub low i6
  let i8 ← wide.Q2
  wide.less i7 i8

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::lifted]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.lifted
  (self : moulin_core.field.Fp) : Result moulin_mpc.ring.int192.I192 := do
  let i ← moulin_core.field.Fp.value self
  let i1 ← glaze_lasting.zq.Q
  moulin_mpc.ring.int192.I192.mul_u64 i1 i

/-- [glaze_lasting_samples::wide::times]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.times
  (a : moulin_mpc.ring.int192.I192) (b : moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  let z ← glaze_lasting.zq.Zq.from_big a
  let z1 ← glaze_lasting.zq.Zq.from_big b
  let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
  let low ← glaze_lasting.zq.Zq.value z2
  let f ← glaze_lasting.draws.mod_p a
  let f1 ← glaze_lasting.draws.mod_p b
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let f3 ← glaze_lasting.draws.mod_p low
  let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
  let f5 ← wide.OVER_Q
  let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f5
  let i ← moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.lifted f6
  moulin_mpc.ring.int192.I192.add low i

/-- [glaze_lasting_samples::wide::fill]: loop body 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.wide.fill_loop.body
  (s : mldsa.keccak.Stream) (out : Slice moulin_mpc.ring.int192.I192)
  (b : Array Std.U8 22#usize) (done1 : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Slice
    moulin_mpc.ring.int192.I192) × (Array Std.U8 22#usize) × Std.Usize)
    (mldsa.keccak.Stream × (Slice moulin_mpc.ring.int192.I192) × (Array Std.U8
    22#usize)))
  := do
  let i := Slice.len out
  if done1 < i
  then
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let b1 := to_slice_mut_back s3
    let s4 ← lift (Array.to_slice b1)
    let i1 ← wide.number s4
    let out1 ← Slice.update out done1 i1
    let i2 ← Slice.index_usize out1 done1
    let i3 ← wide.Q2
    let i4 ← moulin_mpc.ring.int192.I192.less i2 i3
    let i5 ← lift (i4 &&& 1#u64)
    let i6 ← ct.open core.marker.CopyU64 i5
    let i7 ← lift (UScalar.cast .Usize i6)
    let done2 ← done1 + i7
    ok (cont (s2, out1, b1, done2))
  else ok (done (s, out, b))

/-- [glaze_lasting_samples::wide::fill]: loop 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.wide.fill_loop
  (s : mldsa.keccak.Stream) (out : Slice moulin_mpc.ring.int192.I192)
  (b : Array Std.U8 22#usize) (done1 : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice moulin_mpc.ring.int192.I192) × (Array
    Std.U8 22#usize))
  := do
  loop
    (fun (s1, out1, b1, done2) => wide.fill_loop.body s1 out1 b1 done2)
    (s, out, b, done1)

/-- [glaze_lasting_samples::wide::fill]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.fill
  (s : mldsa.keccak.Stream) (out : Slice moulin_mpc.ring.int192.I192) :
  Result (mldsa.keccak.Stream × (Slice moulin_mpc.ring.int192.I192))
  := do
  let b := Array.repeat 22#usize 0#u8
  let (s1, out1, b1) ← wide.fill_loop s out b 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b1
  ok (s1, out1)

/-- [glaze_lasting_samples::wide::pack]: loop body 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.wide.pack_loop.body
  (values : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← Array.index_usize i1 0#usize
    let a ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i3 ← Slice.index_usize values i
    let i4 ← Array.index_usize i3 1#usize
    let a1 ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a1)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let i5 ← Slice.index_usize values i
    let i6 ← Array.index_usize i5 2#usize
    let a2 ← lift (core.num.U64.to_le_bytes i6)
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a2
        { «end» := 6#usize }
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
    ok (cont (iter1, out3))

/-- [glaze_lasting_samples::wide::pack]: loop 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.wide.pack_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice moulin_mpc.ring.int192.I192) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wide.pack_loop.body values iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::wide::pack]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.pack
  (values : Slice moulin_mpc.ring.int192.I192) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← wide.BYTES * i
  let out1 ← alloc.vec.Vec.reserve_exact Global out i1
  let i2 := Slice.len values
  wide.pack_loop { start := 0#usize, «end» := i2 } values out1

/-- [glaze_lasting_samples::wide::unpack]: loop body 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.wide.unpack_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) (below : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × Std.U64) ((alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, below))
  | some i =>
    let i1 ← wide.BYTES * i
    let i2 ← i + 1#usize
    let i3 ← wide.BYTES * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let i4 ← wide.number s
    let out1 ← alloc.vec.Vec.push out i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) out1 i
    let i6 ← wide.Q2
    let i7 ← moulin_mpc.ring.int192.I192.less i5 i6
    let below1 ← lift (below &&& i7)
    ok (cont (iter1, out1, below1))

/-- [glaze_lasting_samples::wide::unpack]: loop 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.wide.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) (below : Std.U64) :
  Result ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × Std.U64)
  := do
  loop
    (fun (iter1, out1, below1) => wide.unpack_loop.body bytes iter1 out1
      below1)
    (iter, out, below)

/-- [glaze_lasting_samples::wide::unpack]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.wide.unpack
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  := do
  let i := Slice.len bytes
  let i1 ← wide.BYTES * count
  if i != i1
  then ok none
  else
    let out := alloc.vec.Vec.with_capacity moulin_mpc.ring.int192.I192 count
    let (out1, below) ←
      wide.unpack_loop { start := 0#usize, «end» := count } bytes out 1#u64
    let i2 ← ct.open core.marker.CopyU64 below
    if i2 = 1#u64
    then ok (some out1)
    else ok none

/-- [glaze_lasting_samples::wide::Modulus::BITS]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible, trait_default]
def _root_.glaze_lasting_samples.wide.Modulus.BITS.default {Self : Type} (ModulusInst : wide.Modulus Self)
  : Result Std.U32 := do
  let i ← ModulusInst.CUT
  176#u32 - i

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::pack]: loop body 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack_loop.body
  (values : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + 1#usize
    let i3 := Slice.len values
    let next ←
      if i2 < i3
      then
        do
        let i4 ← 2#usize * i
        let i5 ← i4 + 1#usize
        let f ← Slice.index_usize values i5
        moulin_core.field.Fp.value f
      else ok 0#u64
    let i4 ← 2#usize * i
    let f ← Slice.index_usize values i4
    let i5 ← moulin_core.field.Fp.value f
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← lift (UScalar.cast .U128 next)
    let i8 ← i7 <<< 44#i32
    let both ← lift (i6 ||| i8)
    let a ← lift (core.num.U128.to_le_bytes both)
    let i9 ← 2#usize * i
    let i10 ← i9 + 1#usize
    let i11 := Slice.len values
    if i10 < i11
    then
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := 11#usize }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := 6#usize }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::pack]: loop 0:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) =>
      moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack_loop.body
      values iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::pack]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack
  (values : Slice moulin_core.field.Fp) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← 44#usize * i
  let i2 ← core.num.Usize.div_ceil i1 8#usize
  let out1 ← alloc.vec.Vec.reserve_exact Global out i2
  let i3 := Slice.len values
  let i4 ← core.num.Usize.div_ceil i3 2#usize
  moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack_loop
    { start := 0#usize, «end» := i4 } values out1

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::dot]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.dot
  (a : Slice moulin_core.field.Fp) (b : Slice moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  moulin_core.field.Fp.dot a b

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::small]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.small
  (x : Std.I64) : Result moulin_core.field.Fp := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← moulin_core.field.P
  let i2 ← lift (core.num.U64.wrapping_add i i1)
  moulin_core.field.Fp.reduce i2

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::split]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.split
  (x : moulin_mpc.ring.int192.I192) :
  Result (moulin_core.field.Fp × moulin_mpc.ring.int192.I192)
  := do
  let i ← Array.index_usize x 2#usize
  let high ← i >>> 4#i32
  let i1 ← Array.index_usize x 0#usize
  let i2 ← Array.index_usize x 1#usize
  let i3 ← Array.index_usize x 2#usize
  let i4 ← lift (i3 &&& 15#u64)
  let i5 ← lift (core.num.U64.wrapping_mul high glaze_lasting.zq.FOLD)
  let rest ←
    moulin_mpc.ring.int192.I192.add (Array.make 3#usize [ i1, i2, i4 ])
      (Array.make 3#usize [ i5, 0#u64, 0#u64 ])
  let i6 ← glaze_lasting.zq.Q
  let i7 ← moulin_mpc.ring.int192.I192.sub rest i6
  let i8 ← moulin_mpc.ring.int192.I192.sign i7
  let under ← core.hint.black_box i8
  let i9 ← lift (core.num.U64.wrapping_add high 1#u64)
  let i10 ← lift (core.num.U64.wrapping_add i9 under)
  let f ← moulin_core.field.Fp.residue i10
  let i11 ← glaze_lasting.zq.Q
  let i12 ← moulin_mpc.ring.int192.I192.sub rest i11
  let i13 ← moulin_mpc.ring.int192.I192.select under rest i12
  ok (f, i13)

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::CELL]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.CELL
  : Result moulin_mpc.ring.int192.I192 :=
  glaze_lasting.zq.Q

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}::CUT]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.CUT
  : Std.U32 :=
  117#u32

/-- Trait implementation: [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for moulin_core::field::Fp}]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[reducible]
impl_def moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus :
  wide.Modulus moulin_core.field.Fp := {
  CUT := ok moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.CUT
  BITS := wide.Modulus.BITS.default
    moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
  CELL := moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.CELL
  coremarkerCopyInst := moulin_core.field.Fp.Insts.CoreMarkerCopy
  coredefaultDefaultInst := moulin_core.field.Fp.Insts.CoreDefaultDefault
  coreopsarithAddInst := moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp
  coreopsarithSubInst := moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp
  coreopsarithMulInst := moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp
  zeroizeDefaultIsZeroesInst :=
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  lifted := moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.lifted
  split := moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.split
  small := moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.small
  dot := moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.dot
  pack := moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack
}

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}::pack]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.pack
  (values : Slice glaze_lasting.zq.Zq) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← glaze_lasting.zq.bytes i
  let out1 ← alloc.vec.Vec.reserve_exact Global out i1
  glaze_lasting.zq.pack values out1

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}::dot]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.dot
  (a : Slice glaze_lasting.zq.Zq) (b : Slice glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  glaze_lasting.zq.dot a b

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}::small]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.small
  (x : Std.I64) : Result glaze_lasting.zq.Zq := do
  glaze_lasting.zq.Zq.from_i64 x

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}::split]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.split
  (x : moulin_mpc.ring.int192.I192) :
  Result (glaze_lasting.zq.Zq × moulin_mpc.ring.int192.I192)
  := do
  let i ← moulin_mpc.ring.int192.I192.shr x 88#u32
  let i1 ← moulin_mpc.ring.int192.I192.low_i128 i
  let high ← lift (IScalar.hcast .U128 i1)
  let i2 ← moulin_mpc.ring.int192.I192.low_i128 x
  let i3 ← lift (IScalar.hcast .U128 i2)
  let i4 ← 1#u128 <<< 88#i32
  let i5 ← i4 - 1#u128
  let low ← lift (i3 &&& i5)
  let f ← moulin_core.field.Fp.reduce_wide high
  let f1 ← wide.STEP
  let i6 ← moulin_core.field.Fp.times f f1
  let i7 ← lift (core.num.U128.wrapping_add i6 low)
  let f2 ← moulin_core.field.Fp.reduce_wide i7
  let i8 ← moulin_core.field.Fp.value f2
  let y ←
    moulin_mpc.ring.int192.I192.sub x (Array.make 3#usize [ i8, 0#u64, 0#u64 ])
  let i9 ← Array.index_usize wide.OVER_P 1#usize
  let high1 ← moulin_mpc.ring.int192.I192.mul_u64 y i9
  let i10 ← Array.index_usize y 0#usize
  let i11 ← Array.index_usize wide.OVER_P 2#usize
  let top ← lift (core.num.U64.wrapping_mul i10 i11)
  let i12 ← Array.index_usize wide.OVER_P 0#usize
  let i13 ← moulin_mpc.ring.int192.I192.mul_u64 y i12
  let i14 ← Array.index_usize high1 0#usize
  let i15 ← Array.index_usize high1 1#usize
  let i16 ← lift (core.num.U64.wrapping_add i15 top)
  let quotient ←
    moulin_mpc.ring.int192.I192.add i13
      (Array.make 3#usize [ 0#u64, i14, i16 ])
  let i17 ← moulin_mpc.ring.int192.I192.low_i128 quotient
  let i18 ← lift (IScalar.hcast .U128 i17)
  let i19 ← Array.index_usize quotient 2#usize
  let z ← glaze_lasting.zq.Zq.from_words i18 i19
  ok (z, Array.make 3#usize [ i8, 0#u64, 0#u64 ])

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}::lifted]:
    Source: 'glaze/lasting-samples/src/wide.rs' -/
def _root_.glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.lifted
  (self : glaze_lasting.zq.Zq) : Result moulin_mpc.ring.int192.I192 := do
  let i ← glaze_lasting.zq.Zq.value self
  let i1 ← moulin_core.field.P
  moulin_mpc.ring.int192.I192.mul_u64 i i1

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}::CELL]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.CELL
  : Result moulin_mpc.ring.int192.I192 := do
  let i ← moulin_core.field.P
  ok (Array.make 3#usize [ i, 0#u64, 0#u64 ])

/-- [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}::CUT]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.CUT : Std.U32 :=
  28#u32

/-- Trait implementation: [glaze_lasting_samples::wide::{impl glaze_lasting_samples::wide::Modulus for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
@[reducible]
impl_def glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus :
  wide.Modulus glaze_lasting.zq.Zq := {
  CUT := ok glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.CUT
  BITS := wide.Modulus.BITS.default
    glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
  CELL := glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.CELL
  coremarkerCopyInst := glaze_lasting.zq.Zq.Insts.CoreMarkerCopy
  coredefaultDefaultInst := glaze_lasting.zq.Zq.Insts.CoreDefaultDefault
  coreopsarithAddInst := glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq
  coreopsarithSubInst := glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq
  coreopsarithMulInst := glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq
  zeroizeDefaultIsZeroesInst :=
    glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes
  lifted := glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.lifted
  split := glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.split
  small := glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.small
  dot := glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.dot
  pack := glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.pack
}

end glaze_lasting_samples
