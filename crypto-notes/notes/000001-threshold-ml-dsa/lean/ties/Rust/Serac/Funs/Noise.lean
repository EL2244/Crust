-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.MoulinCore.Models.Hash
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Isqrt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::noise::streams]:
    Source: 'serac/src/noise.rs' -/
def _root_.serac.noise.streams
  (seed : Array Std.U8 64#usize) (first : Std.U64) :
  Result (Array moulin_core.hash.Stream 4#usize)
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← moulin_core.hash.seeded s s1 first
  let s3 ← lift (Array.to_slice seed)
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i ← first + 1#u64
  let s5 ← moulin_core.hash.seeded s3 s4 i
  let s6 ← lift (Array.to_slice seed)
  let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i1 ← first + 2#u64
  let s8 ← moulin_core.hash.seeded s6 s7 i1
  let s9 ← lift (Array.to_slice seed)
  let s10 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i2 ← first + 3#u64
  let s11 ← moulin_core.hash.seeded s9 s10 i2
  ok (Array.make 4#usize [ s2, s5, s8, s11 ])

/-- [serac::noise::{serac::noise::Noise}::draw]: loop body 0:
    Source: 'serac/src/noise.rs' -/
@[rust_loop_body]
def _root_.serac.noise.Noise.draw_loop0.body
  (a : Slice Std.U32)
  (first : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (y : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some l =>
    let i ← lift (UScalar.hcast .I64 mldsa.ring.Q)
    let i1 ← Slice.index_usize a l
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← lift (core.num.I64.wrapping_mul i i2)
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) first
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v l
    let i5 ← lift (core.num.I64.wrapping_add i3 i4)
    let i6 ← 1#i64 <<< 16#i32
    let fine ← lift (core.num.I64.wrapping_add i5 i6)
    let i7 ← fine >>> 17#i32
    let i8 ← mldsa.ring.reduce_signed i7
    let y1 ← alloc.vec.Vec.push y i8
    ok (cont (iter1, y1))

/-- [serac::noise::{serac::noise::Noise}::draw]: loop 0:
    Source: 'serac/src/noise.rs' -/
@[rust_loop]
def _root_.serac.noise.Noise.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (y : alloc.vec.Vec Std.U32)
  (first : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, y1) => noise.Noise.draw_loop0.body a first iter1 y1)
    (iter, y)

/-- [serac::noise::{serac::noise::Noise}::draw]: loop body 1:
    Source: 'serac/src/noise.rs' -/
@[rust_loop_body]
def _root_.serac.noise.Noise.draw_loop1.body
  (second : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) second
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v l
    let i1 ← mldsa.ring.reduce_signed i
    let low1 ← alloc.vec.Vec.push low i1
    ok (cont (iter1, low1))

/-- [serac::noise::{serac::noise::Noise}::draw]: loop 1:
    Source: 'serac/src/noise.rs' -/
@[rust_loop]
def _root_.serac.noise.Noise.draw_loop1
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec Std.U32)
  (second : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, low1) => noise.Noise.draw_loop1.body second iter1 low1)
    (iter, low)

/-- [serac::noise::{serac::noise::Noise}::draw]:
    Source: 'serac/src/noise.rs' -/
def _root_.serac.noise.Noise.draw
  (self : noise.Noise) (seed : Array Std.U8 64#usize) (a : Slice Std.U32)
  (y : alloc.vec.Vec Std.U32) (low : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let a1 ← noise.streams seed 0#u64
  let g ← Array.index_usize self.chains 0#usize
  let first ← moulin_core.gauss.sample a1 g profile.NONCE
  let a2 ← noise.streams seed 4#u64
  let g1 ← Array.index_usize self.chains 1#usize
  let second ← moulin_core.gauss.sample a2 g1 profile.CORE
  let y1 ←
    noise.Noise.draw_loop0 { start := 0#usize, «end» := profile.NONCE } a y
      first
  let low1 ←
    noise.Noise.draw_loop1 { start := 0#usize, «end» := profile.CORE } low
      second
  ok (y1, low1)

/-- [serac::noise::square]:
    Source: 'serac/src/noise.rs' -/
def _root_.serac.noise.square (i : Std.Usize) : Result Std.U128 := do
  let a ← moulin_core.gauss.WEIGHTS
  let i1 ← Array.index_usize a i
  let i2 ← lift (UScalar.cast .U128 i1)
  let a1 ← moulin_core.gauss.WEIGHTS
  let i3 ← Array.index_usize a1 i
  let i4 ← lift (UScalar.cast .U128 i3)
  i2 * i4

/-- [serac::noise::chain]: loop body 0:
    Source: 'serac/src/noise.rs' -/
@[rust_loop_body]
def _root_.serac.noise.chain_loop.body
  (least : Std.U128) (draws : Std.Usize) (sum : Std.U128) :
  Result (ControlFlow (Std.Usize × Std.U128) (Std.Usize × Std.U128))
  := do
  let i ← noise.square draws
  let i1 ← sum + i
  if i1 < least
  then
    let i2 ← noise.square draws
    let sum1 ← sum + i2
    let draws1 ← draws + 1#usize
    ok (cont (draws1, sum1))
  else ok (done (draws, sum))

/-- [serac::noise::chain]: loop 0:
    Source: 'serac/src/noise.rs' -/
@[rust_loop]
def _root_.serac.noise.chain_loop
  (least : Std.U128) (draws : Std.Usize) (sum : Std.U128) :
  Result (Std.Usize × Std.U128)
  := do
  loop
    (fun (draws1, sum1) => noise.chain_loop.body least draws1 sum1)
    (draws, sum)

/-- [serac::noise::chain]:
    Source: 'serac/src/noise.rs' -/
def _root_.serac.noise.chain
  (least : Std.U128) : Result moulin_core.gauss.widths.Gaussian := do
  let (draws, sum) ← noise.chain_loop least 0#usize 0#u128
  let i ← least - sum
  let i1 ← i - 1#u128
  let i2 ← core.num.U128.isqrt i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← i3 + 1#u64
  moulin_core.gauss.Gaussian.plus draws i4

/-- [serac::noise::{serac::noise::Noise}::new]:
    Source: 'serac/src/noise.rs' -/
def _root_.serac.noise.Noise.new (p : profile.Profile) : Result noise.Noise := do
  let i ← p.t - p.cores.f
  let i1 ← lift (UScalar.cast .U128 i)
  let under ← 17424#u128 * i1
  let i2 ← lift (UScalar.cast .U128 p.scale)
  let i3 ← lift (UScalar.cast .U128 mldsa.ring.Q)
  let step ← i2 * i3
  let i4 ← 170#u128 * step
  let i5 ← i4 * step
  let i6 ← 3200#u128 * 1183#u128
  let i7 ← i6 * 1183#u128
  let i8 ← i7 <<< 34#i32
  let first ← i5 + i8
  let i9 ← core.num.U128.div_ceil first under
  let g ← noise.chain i9
  let i10 ← 100#u128 * 1200#u128
  let i11 ← i10 * 1200#u128
  let i12 ← core.num.U128.div_ceil i11 under
  let g1 ← noise.chain i12
  ok { chains := (Array.make 2#usize [ g, g1 ]) }

end serac
