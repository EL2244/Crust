-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Arith
import Rust.Graupel.Funs.SamplerTable
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::sampler::raised]:
    Source: 'graupel/core/src/sampler.rs' -/
def _root_.graupel.sampler.raised (y : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let i ← arith.if_negative y m
  ok (core.num.U64.wrapping_add y i)

/-- [graupel::sampler::centre]:
    Source: 'graupel/core/src/sampler.rs' -/
def _root_.graupel.sampler.centre
  (x : Std.U128) (m : Std.U64) (bits : Std.U32) :
  Result (Std.I64 × Std.I64)
  := do
  let i ← lift (UScalar.cast .U128 m)
  let i1 ← lift (UScalar.cast .U64 x)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← lift (core.num.U128.wrapping_mul i i2)
  let low ← i3 >>> 64#i32
  let i4 ← lift (UScalar.cast .U128 m)
  let i5 ← x >>> 64#i32
  let i6 ← lift (core.num.U128.wrapping_mul i4 i5)
  let product ← lift (core.num.U128.wrapping_add i6 low)
  let i7 ← product >>> 64#i32
  let i8 ← lift (UScalar.hcast .I64 i7)
  let i9 ← lift (UScalar.cast .U64 product)
  let i10 ← 63#u32 - bits
  let i11 ← i9 >>> i10
  let i12 ← lift (core.num.U64.wrapping_add i11 1#u64)
  let i13 ← i12 >>> 1#i32
  let i14 ← lift (UScalar.hcast .I64 i13)
  ok (i8, i14)

/-- [graupel::sampler::LOW]: loop body 0:
    Source: 'graupel/core/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel.sampler.LOW_loop.body
  (words : Array Std.I64 160#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.I64 160#usize) × Std.Usize) (Array Std.I64
    160#usize))
  := do
  let s ← lift (Array.to_slice sampler.table.TABLE)
  let i := Slice.len s
  if k < i
  then
    let i1 ← Array.index_usize sampler.table.TABLE k
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← lift (i2 ^^^ core.num.I64.MIN)
    let a ← Array.update words k i3
    let k1 ← k + 1#usize
    ok (cont (a, k1))
  else ok (done words)

/-- [graupel::sampler::LOW]: loop 0:
    Source: 'graupel/core/src/lib.rs' -/
@[rust_loop]
def _root_.graupel.sampler.LOW_loop
  (words : Array Std.I64 160#usize) (k : Std.Usize) :
  Result (Array Std.I64 160#usize)
  := do
  loop
    (fun (words1, k1) => sampler.LOW_loop.body words1 k1)
    (words, k)

/-- [graupel::sampler::LOW]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.LOW : Result (Array Std.I64 160#usize) :=
  let words := Array.repeat 160#usize core.num.I64.MIN
  sampler.LOW_loop words 0#usize

/-- [graupel::sampler::HIGH]: loop body 0:
    Source: 'graupel/core/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel.sampler.HIGH_loop.body
  (words : Array Std.I64 160#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.I64 160#usize) × Std.Usize) (Array Std.I64
    160#usize))
  := do
  let s ← lift (Array.to_slice sampler.table.TABLE)
  let i := Slice.len s
  if k < i
  then
    let i1 ← Array.index_usize sampler.table.TABLE k
    let i2 ← i1 >>> 64#i32
    let i3 ← lift (UScalar.hcast .I64 i2)
    let a ← Array.update words k i3
    let k1 ← k + 1#usize
    ok (cont (a, k1))
  else ok (done words)

/-- [graupel::sampler::HIGH]: loop 0:
    Source: 'graupel/core/src/lib.rs' -/
@[rust_loop]
def _root_.graupel.sampler.HIGH_loop
  (words : Array Std.I64 160#usize) (k : Std.Usize) :
  Result (Array Std.I64 160#usize)
  := do
  loop
    (fun (words1, k1) => sampler.HIGH_loop.body words1 k1)
    (words, k)

/-- [graupel::sampler::HIGH]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.HIGH : Result (Array Std.I64 160#usize) :=
  let words := Array.repeat 160#usize 0#i64
  sampler.HIGH_loop words 0#usize

/-- [graupel::sampler::ENTRIES]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible] def _root_.graupel.sampler.ENTRIES : Std.Usize := 160#usize

/-- [graupel::sampler::gauss]: loop body 0:
    Source: 'graupel/core/src/sampler.rs' -/
@[rust_loop_body]
def _root_.graupel.sampler.gauss_loop.body
  (high : Std.I64) (low : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (size : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some k =>
    let a ← sampler.HIGH
    let i ← Array.index_usize a k
    let i1 ← lift (core.num.I64.wrapping_sub high i)
    let a1 ← sampler.LOW
    let i2 ← Array.index_usize a1 k
    let i3 ← lift (IScalar.cast_fromBool .I64 (low < i2))
    let i4 ← lift (core.num.I64.wrapping_sub i1 i3)
    let i5 ← i4 >>> 63#i32
    let size1 ← lift (core.num.I64.wrapping_sub size i5)
    ok (cont (iter1, size1))

/-- [graupel::sampler::gauss]: loop 0:
    Source: 'graupel/core/src/sampler.rs' -/
@[rust_loop]
def _root_.graupel.sampler.gauss_loop
  (iter : core.ops.range.Range Std.Usize) (high : Std.I64) (low : Std.I64)
  (size : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, size1) => sampler.gauss_loop.body high low iter1 size1)
    (iter, size)

/-- [graupel::sampler::gauss]:
    Source: 'graupel/core/src/sampler.rs' -/
def _root_.graupel.sampler.gauss (bytes : Array Std.U8 16#usize) : Result Std.I64 := do
  let x ← lift (core.num.U128.from_le_bytes bytes)
  let i ← x >>> 65#i32
  let high ← lift (UScalar.hcast .I64 i)
  let i1 ← x >>> 1#i32
  let i2 ← lift (UScalar.hcast .I64 i1)
  let low ← lift (i2 ^^^ core.num.I64.MIN)
  let i3 ← lift (x &&& 1#u128)
  let i4 ← lift (UScalar.hcast .I64 i3)
  let sign ← -. i4
  let size ←
    sampler.gauss_loop { start := 0#usize, «end» := sampler.ENTRIES } high low
      0#i64
  let sign1 ← core.hint.black_box sign
  let i5 ← lift (size ^^^ sign1)
  ok (core.num.I64.wrapping_sub i5 sign1)

/-- [graupel::sampler::WEIGHTS]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.WEIGHTS : Array Std.I128 26#usize :=
  Array.make 26#usize [
    1#i128, 6#i128, 41#i128, 281#i128, 1926#i128, 13201#i128, 90481#i128,
    620166#i128, 4250681#i128, 29134601#i128, 199691526#i128, 1368706081#i128,
    9381251041#i128, 64300051206#i128, 440719107401#i128, 3020733700601#i128,
    20704416796806#i128, 141910183877041#i128, 972666870342481#i128,
    6666757908520326#i128, 45694638489299801#i128, 313195711516578281#i128,
    2146675342126748166#i128, 14713531683370658881#i128,
    100848046441467864001#i128, 691222793406904389126#i128
    ]

/-- [graupel::sampler::weighted]: loop body 0:
    Source: 'graupel/core/src/sampler.rs' -/
@[rust_loop_body]
def _root_.graupel.sampler.weighted_loop.body
  (bytes : Slice Std.U8) (count : Std.Usize) (last : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← i + 1#usize
    let weight ←
      if i1 = count
      then ok last
      else Array.index_usize sampler.WEIGHTS i
    let draw := Array.repeat 16#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut draw)
    let i2 ← 16#usize * i
    let i3 ← i + 1#usize
    let i4 ← 16#usize * i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i2, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let draw1 := to_slice_mut_back s2
    let i5 ← sampler.gauss draw1
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← lift (core.num.I128.wrapping_mul weight i6)
    let sum1 ← lift (core.num.I128.wrapping_add sum i7)
    ok (cont (iter1, sum1))

/-- [graupel::sampler::weighted]: loop 0:
    Source: 'graupel/core/src/sampler.rs' -/
@[rust_loop]
def _root_.graupel.sampler.weighted_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (count : Std.Usize) (last : Std.I128) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => sampler.weighted_loop.body bytes count last iter1
      sum1)
    (iter, sum)

/-- [graupel::sampler::weighted]:
    Source: 'graupel/core/src/sampler.rs' -/
@[reducible]
def _root_.graupel.sampler.weighted
  (bytes : Slice Std.U8) (count : Std.Usize) (last : Std.I128) :
  Result Std.I128
  := do
  sampler.weighted_loop { start := 0#usize, «end» := count } bytes count last
    0#i128

/-- [graupel::sampler::DRAWS]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible] def _root_.graupel.sampler.DRAWS : Std.Usize := 20#usize

/-- [graupel::sampler::round_one]:
    Source: 'graupel/core/src/sampler.rs' -/
def _root_.graupel.sampler.round_one
  (bytes : Slice Std.U8) (noise : sampler.Noise) (x : Std.U128) (m : Std.U64) :
  Result Std.U64
  := do
  let (whole, rest) ← sampler.centre x m noise.bits
  let i ← lift (IScalar.cast .I128 noise.last)
  let i1 ← sampler.weighted bytes sampler.DRAWS i
  let d ← lift (IScalar.cast .I64 i1)
  let i2 ← lift (core.num.I64.wrapping_add rest d)
  let i3 ← noise.bits - 1#u32
  let i4 ← 1#i64 <<< i3
  let i5 ← lift (core.num.I64.wrapping_add i2 i4)
  let i6 ← i5 >>> noise.bits
  let y ← lift (core.num.I64.wrapping_add whole i6)
  let i7 ← lift (IScalar.hcast .U64 y)
  let i8 ← sampler.raised i7 m
  let i9 ← lift (core.num.U64.wrapping_sub i8 m)
  sampler.raised i9 m

/-- [graupel::sampler::BYTES]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.BYTES : Result Std.Usize := 16#usize * sampler.DRAWS

/-- [graupel::sampler::round_noisily]: loop body 0:
    Source: 'graupel/core/src/sampler.rs' -/
@[rust_loop_body]
def _root_.graupel.sampler.round_noisily_loop.body
  (bytes : Slice Std.U8) (noise : sampler.Noise) (x : Slice Std.U128)
  (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← sampler.BYTES
    let i2 ← i1 * i
    let i3 ← i + 1#usize
    let i4 ← sampler.BYTES
    let i5 ← i4 * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i2, «end» := i5 }
    let i6 ← Slice.index_usize x i
    let i7 ← sampler.round_one s noise i6 m
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let v1 := index_mut_back i7
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel::sampler::round_noisily]: loop 0:
    Source: 'graupel/core/src/sampler.rs' -/
@[rust_loop]
def _root_.graupel.sampler.round_noisily_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (noise : sampler.Noise) (x : Slice Std.U128) (m : Std.U64)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => sampler.round_noisily_loop.body bytes noise x m iter1
      out1)
    (iter, out)

/-- [graupel::sampler::round_noisily]:
    Source: 'graupel/core/src/sampler.rs' -/
def _root_.graupel.sampler.round_noisily
  (bytes : Slice Std.U8) (noise : sampler.Noise) (x : Slice Std.U128)
  (m : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len x
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len x
  sampler.round_noisily_loop { start := 0#usize, «end» := i1 } bytes noise x m
    out

/-- [graupel::sampler::DITHER_Y_PRIME]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.DITHER_Y_PRIME : Result sampler.Noise := do
  let i ← 765#i64 <<< 42#i32
  ok { last := i, bits := 45#u32 }

/-- [graupel::sampler::DITHER_Y]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.DITHER_Y : Result sampler.Noise := do
  let i ← 587#i64 <<< 43#i32
  ok { last := i, bits := 43#u32 }

/-- [graupel::sampler::FLOOD]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.FLOOD : Result sampler.Noise := do
  let i ← 611#i64 <<< 43#i32
  ok { last := i, bits := 55#u32 }

/-- [graupel::sampler::LOCK_NOISE]
    Source: 'graupel/core/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sampler.LOCK_NOISE : Result sampler.Noise := do
  let i ← 650#i64 <<< 43#i32
  ok { last := i, bits := 54#u32 }

end graupel
