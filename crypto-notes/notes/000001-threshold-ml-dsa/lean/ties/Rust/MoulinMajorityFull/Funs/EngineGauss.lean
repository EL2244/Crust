-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.EngineGaussScan
import Rust.MoulinMajorityFull.Funs.EngineGaussTables
import Rust.MoulinMajorityFull.Funs.EngineMod
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.EngineGauss
import Rust.MoulinMajorityFull.Types.EngineGaussScan
import Rust.MoulinMajorityFull.Types.EngineMod
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::engine::gauss::chain]: loop body 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.gauss.chain_loop.body
  (weights : Array Std.U64 20#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 20#usize) × Std.Usize) (Array Std.U64
    20#usize))
  := do
  if i < 20#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize weights i1
    let i3 ← 7#u64 * i2
    let i4 ←
      if i = 1#usize
      then ok 1#u64
      else do
           let i5 ← i - 2#usize
           Array.index_usize weights i5
    let i5 ← i3 - i4
    let a ← Array.update weights i i5
    let i6 ← i + 1#usize
    ok (cont (a, i6))
  else ok (done weights)

/-- [moulin_majority_full::engine::gauss::chain]: loop 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.gauss.chain_loop
  (weights : Array Std.U64 20#usize) (i : Std.Usize) :
  Result (Array Std.U64 20#usize)
  := do
  loop
    (fun (weights1, i1) => engine.gauss.chain_loop.body weights1 i1)
    (weights, i)

/-- [moulin_majority_full::engine::gauss::chain]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.chain : Result (Array Std.U64 20#usize) := do
  let weights := Array.repeat 20#usize 1#u64
  engine.gauss.chain_loop weights 1#usize

/-- [moulin_majority_full::engine::gauss::WEIGHTS]
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.engine.gauss.WEIGHTS : Result (Array Std.U64 20#usize) :=
  engine.gauss.chain

/-- [moulin_majority_full::engine::widths::square]: loop body 0:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.widths.square_loop.body
  (gaussian : engine.widths.Gaussian) (sum : Std.U128) (i : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize) (Std.U64 × Std.U128))
  := do
  if i < gaussian.draws
  then
    let a ← engine.gauss.WEIGHTS
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U128 i1)
    let a1 ← engine.gauss.WEIGHTS
    let i3 ← Array.index_usize a1 i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 * i4
    let sum1 ← sum + i5
    let i6 ← i + 1#usize
    ok (cont (sum1, i6))
  else ok (done (gaussian.extra, sum))

/-- [moulin_majority_full::engine::widths::square]: loop 0:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.widths.square_loop
  (gaussian : engine.widths.Gaussian) (sum : Std.U128) (i : Std.Usize) :
  Result (Std.U64 × Std.U128)
  := do
  loop
    (fun (sum1, i1) => engine.widths.square_loop.body gaussian sum1 i1)
    (sum, i)

/-- [moulin_majority_full::engine::widths::square]:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
def _root_.moulin_majority_full.engine.widths.square
  (gaussian : engine.widths.Gaussian) : Result Std.U128 := do
  let (i, sum) ← engine.widths.square_loop gaussian 0#u128 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← lift (UScalar.cast .U128 i)
  let i3 ← i1 * i2
  sum + i3

/-- [moulin_majority_full::engine::gauss::{moulin_majority_full::engine::widths::Gaussian}::plus]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.Gaussian.plus
  (draws : Std.Usize) (weight : Std.U64) : Result engine.widths.Gaussian := do
  ok { draws, extra := weight }

/-- [moulin_majority_full::engine::gauss::{moulin_majority_full::engine::widths::Gaussian}::levels]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.Gaussian.levels
  (draws : Std.Usize) : Result engine.widths.Gaussian := do
  ok { draws, extra := 0#u64 }

/-- [moulin_majority_full::engine::widths::narrowed]: loop body 0:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.widths.narrowed_loop0.body
  (share : Std.U128) (draws : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let g ← engine.gauss.Gaussian.levels draws
  let i ← engine.widths.square g
  if i > share
  then let draws1 ← draws - 1#usize
       ok (cont draws1)
  else ok (done draws)

/-- [moulin_majority_full::engine::widths::narrowed]: loop 0:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.widths.narrowed_loop0
  (share : Std.U128) (draws : Std.Usize) : Result Std.Usize := do
  loop
    (fun draws1 => engine.widths.narrowed_loop0.body share draws1)
    draws

/-- [moulin_majority_full::engine::widths::narrowed]: loop body 1:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.widths.narrowed_loop1.body
  (rest : Std.U128) (shift : Std.I64) (top : Std.U64) :
  Result (ControlFlow Std.U64 Std.U64)
  := do
  let i ← top <<< shift
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← top <<< shift
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i1 * i3
  if i4 < rest
  then let top1 ← top + 1#u64
       ok (cont top1)
  else ok (done top)

/-- [moulin_majority_full::engine::widths::narrowed]: loop 1:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.widths.narrowed_loop1
  (rest : Std.U128) (shift : Std.I64) (top : Std.U64) : Result Std.U64 := do
  loop
    (fun top1 => engine.widths.narrowed_loop1.body rest shift top1)
    top

/-- [moulin_majority_full::engine::widths::narrowed]:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
def _root_.moulin_majority_full.engine.widths.narrowed
  (whole : engine.widths.Gaussian) (f : Std.Usize) :
  Result engine.widths.Gaussian
  := do
  let i ← engine.widths.square whole
  let i1 ← lift (UScalar.cast .U128 f)
  let i2 ← i + i1
  let i3 ← lift (UScalar.cast .U128 f)
  let i4 ← i3 + 1#u128
  let share ← i2 / i4
  let draws ← engine.widths.narrowed_loop0 share 20#usize
  let g ← engine.gauss.Gaussian.levels draws
  let i5 ← engine.widths.square g
  let rest ← share - i5
  let i6 ← lift (core.num.U128.leading_zeros rest)
  let i7 ← lift (UScalar.hcast .I64 i6)
  let i8 ← 128#i64 - i7
  let i9 ← i8 + 1#i64
  let i10 ← i9 / 2#i64
  let shift ← i10 - 10#i64
  massert (shift >= 0#i64)
  let top ← engine.widths.narrowed_loop1 rest shift 0#u64
  massert (top <= 1024#u64)
  let i11 ← top <<< shift
  engine.gauss.Gaussian.plus draws i11

/-- [moulin_majority_full::engine::widths::WHOLE_DITHER]
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.engine.widths.WHOLE_DITHER
  : Result (Array engine.widths.Gaussian 2#usize) := do
  let i ← 715#u64 <<< 44#i32
  let g ← engine.gauss.Gaussian.plus 20#usize i
  let i1 ← 925#u64 <<< 41#i32
  let g1 ← engine.gauss.Gaussian.plus 19#usize i1
  ok (Array.make 2#usize [ g, g1 ])

/-- [moulin_majority_full::engine::widths::MOST_F]
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.engine.widths.MOST_F : Std.Usize := 63#usize

/-- [moulin_majority_full::engine::widths::{impl core::clone::Clone for moulin_majority_full::engine::widths::Gaussian}::clone]:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
def _root_.moulin_majority_full.engine.widths.Gaussian.Insts.CoreCloneClone.clone
  (self : engine.widths.Gaussian) : Result engine.widths.Gaussian := do
  ok self

/-- Trait implementation: [moulin_majority_full::engine::widths::{impl core::clone::Clone for moulin_majority_full::engine::widths::Gaussian}]
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.widths.Gaussian.Insts.CoreCloneClone : core.clone.Clone
  engine.widths.Gaussian := {
  clone := engine.widths.Gaussian.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::engine::widths::shared_dithers]: loop body 0:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.widths.shared_dithers_loop.body
  (shared_dithers : Array (Array engine.widths.Gaussian 2#usize) 63#usize)
  (f : Std.Usize) :
  Result (ControlFlow ((Array (Array engine.widths.Gaussian 2#usize) 63#usize)
    × Std.Usize) (Array (Array engine.widths.Gaussian 2#usize) 63#usize))
  := do
  if f <= engine.widths.MOST_F
  then
    let a ← engine.widths.WHOLE_DITHER
    let g ← Array.index_usize a 0#usize
    let g1 ← engine.widths.narrowed g f
    let a1 ← engine.widths.WHOLE_DITHER
    let g2 ← Array.index_usize a1 1#usize
    let g3 ← engine.widths.narrowed g2 f
    let i ← f - 1#usize
    let a2 ←
      Array.update shared_dithers i (Array.make 2#usize [ g1, g3 ] : Array
        engine.widths.Gaussian 2#usize)
    let f1 ← f + 1#usize
    ok (cont (a2, f1))
  else ok (done shared_dithers)

/-- [moulin_majority_full::engine::widths::shared_dithers]: loop 0:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.widths.shared_dithers_loop
  (shared_dithers : Array (Array engine.widths.Gaussian 2#usize) 63#usize)
  (f : Std.Usize) :
  Result (Array (Array engine.widths.Gaussian 2#usize) 63#usize)
  := do
  loop
    (fun (shared_dithers1, f1) => engine.widths.shared_dithers_loop.body
      shared_dithers1 f1)
    (shared_dithers, f)

/-- [moulin_majority_full::engine::widths::shared_dithers]:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
def _root_.moulin_majority_full.engine.widths.shared_dithers
  : Result (Array (Array engine.widths.Gaussian 2#usize) 63#usize) := do
  let g ← engine.gauss.Gaussian.levels 1#usize
  let a := Array.repeat 2#usize g
  let shared_dithers := Array.repeat 63#usize a
  engine.widths.shared_dithers_loop shared_dithers 1#usize

/-- [moulin_majority_full::engine::widths::SHARED_DITHERS]
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.engine.widths.SHARED_DITHERS
  : Result (Array (Array engine.widths.Gaussian 2#usize) 63#usize) :=
  engine.widths.shared_dithers

/-- [moulin_majority_full::engine::widths::shared_dither]:
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
def _root_.moulin_majority_full.engine.widths.shared_dither
  (f : Std.Usize) (part : Std.Usize) : Result engine.widths.Gaussian := do
  massert (1#usize <= f)
  massert (f <= engine.widths.MOST_F)
  massert ((part = 1#usize) || (part = 2#usize))
  if part = 1#usize
  then
    let a ← engine.widths.SHARED_DITHERS
    let a1 ← core.hint.black_box a
    let i ← f - 1#usize
    let i1 ← part - 1#usize
    let a2 ← Array.index_usize a1 i
    Array.index_usize a2 i1
  else
    let a ← engine.widths.SHARED_DITHERS
    let a1 ← core.hint.black_box a
    let i ← f - 1#usize
    let i1 ← part - 1#usize
    let a2 ← Array.index_usize a1 i
    Array.index_usize a2 i1

/-- [moulin_majority_full::engine::gauss::plus]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.plus
  (sums : Array Std.U64 4#usize) (drawn : Array Std.U64 4#usize)
  (limb : Std.U32) :
  Result (Array Std.U64 4#usize)
  := do
  let limb1 ← lift (UScalar.cast .U64 limb)
  let i ← Array.index_usize sums 0#usize
  let i1 ← Array.index_usize drawn 0#usize
  let i2 ← lift (core.num.U64.wrapping_mul i1 limb1)
  let i3 ← lift (core.num.U64.wrapping_add i i2)
  let i4 ← Array.index_usize sums 1#usize
  let i5 ← Array.index_usize drawn 1#usize
  let i6 ← lift (core.num.U64.wrapping_mul i5 limb1)
  let i7 ← lift (core.num.U64.wrapping_add i4 i6)
  let i8 ← Array.index_usize sums 2#usize
  let i9 ← Array.index_usize drawn 2#usize
  let i10 ← lift (core.num.U64.wrapping_mul i9 limb1)
  let i11 ← lift (core.num.U64.wrapping_add i8 i10)
  let i12 ← Array.index_usize sums 3#usize
  let i13 ← Array.index_usize drawn 3#usize
  let i14 ← lift (core.num.U64.wrapping_mul i13 limb1)
  let i15 ← lift (core.num.U64.wrapping_add i12 i14)
  ok (Array.make 4#usize [ i3, i7, i11, i15 ])

/-- [moulin_majority_full::engine::gauss::limbs]: loop body 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.gauss.limbs_loop.body
  (weights : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (scan : engine.gauss.scan.Scan) (low : Array Std.U64 4#usize)
  (high : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.gauss.scan.Scan × (Array Std.U64 4#usize) × (Array Std.U64 4#usize))
    (engine.gauss.scan.Scan × (Array Std.U64 4#usize) × (Array Std.U64
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (scan, low, high))
  | some k =>
    let (drawn, scan1) ← engine.gauss.scan.Scan.next scan
    let i ← Slice.index_usize weights k
    let i1 ← lift (UScalar.cast .U32 i)
    let low1 ← engine.gauss.plus low drawn i1
    let i2 ← Slice.index_usize weights k
    let i3 ← i2 >>> 32#i32
    let i4 ← lift (UScalar.cast .U32 i3)
    let high1 ← engine.gauss.plus high drawn i4
    ok (cont (iter1, scan1, low1, high1))

/-- [moulin_majority_full::engine::gauss::limbs]: loop 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.gauss.limbs_loop
  (iter : core.ops.range.Range Std.Usize) (scan : engine.gauss.scan.Scan)
  (weights : Slice Std.U64) (low : Array Std.U64 4#usize)
  (high : Array Std.U64 4#usize) :
  Result (engine.gauss.scan.Scan × (Array Std.U64 4#usize) × (Array Std.U64
    4#usize))
  := do
  loop
    (fun (iter1, scan1, low1, high1) => engine.gauss.limbs_loop.body weights
      iter1 scan1 low1 high1)
    (iter, scan, low, high)

/-- [moulin_majority_full::engine::gauss::limbs]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.limbs
  (scan : engine.gauss.scan.Scan) (weights : Slice Std.U64) :
  Result ((Array (Array Std.U64 4#usize) 2#usize) × engine.gauss.scan.Scan)
  := do
  let low := Array.repeat 4#usize 0#u64
  let high := Array.repeat 4#usize 0#u64
  let i := Slice.len weights
  let (scan1, low1, high1) ←
    engine.gauss.limbs_loop { start := 0#usize, «end» := i } scan weights low
      high
  ok (Array.make 2#usize [ low1, high1 ], scan1)

/-- [moulin_majority_full::engine::gauss::{moulin_majority_full::engine::widths::Gaussian}::weights]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.Gaussian.weights
  (self : engine.widths.Gaussian) : Result (alloc.vec.Vec Std.U64) := do
  let a ← engine.gauss.WEIGHTS
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a
      { «end» := self.draws }
  let weights ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  if self.extra != 0#u64
  then alloc.vec.Vec.push weights self.extra
  else ok weights

/-- [moulin_majority_full::engine::gauss::{moulin_majority_full::engine::widths::Gaussian}::sum]: loop body 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.gauss.Gaussian.sum_loop.body
  (weights : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weights i
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::engine::gauss::{moulin_majority_full::engine::widths::Gaussian}::sum]: loop 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.gauss.Gaussian.sum_loop
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U64)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => engine.gauss.Gaussian.sum_loop.body weights iter1
      sum1)
    (iter, sum)

/-- [moulin_majority_full::engine::gauss::{moulin_majority_full::engine::widths::Gaussian}::sum]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.Gaussian.sum
  (self : engine.widths.Gaussian) : Result Std.U64 := do
  let weights ← engine.gauss.Gaussian.weights self
  let i := alloc.vec.Vec.len weights
  engine.gauss.Gaussian.sum_loop { start := 0#usize, «end» := i } weights 0#u64

/-- [moulin_majority_full::engine::gauss::{moulin_majority_full::engine::widths::Gaussian}::top]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.Gaussian.top
  (self : engine.widths.Gaussian) : Result Std.U64 := do
  let i ← engine.gauss.Gaussian.sum self
  let s ← lift (Array.to_slice engine.gauss.tables.WIDE)
  let i1 := Slice.len s
  let i2 ← lift (UScalar.cast .U64 i1)
  i * i2

/-- [moulin_majority_full::engine::gauss::sample]: loop body 1:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.gauss.sample_loop0_loop0.body
  (bias : Std.U64) (sums : Array (Array Std.U64 4#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.I64))) (secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some j =>
    let a ← Array.index_usize sums 0#usize
    let i ← Array.index_usize a j
    let a1 ← Array.index_usize sums 1#usize
    let i1 ← Array.index_usize a1 j
    let i2 ← i1 <<< 32#i32
    let i3 ← lift (core.num.U64.wrapping_add i i2)
    let i4 ← lift (core.num.U64.wrapping_sub i3 bias)
    let i5 ← lift (UScalar.hcast .I64 i4)
    let values1 ←
      secret.SecretVec.push I64.Insts.ZeroizeDefaultIsZeroes values i5
    ok (cont (iter1, values1))

/-- [moulin_majority_full::engine::gauss::sample]: loop 1:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.gauss.sample_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bias : Std.U64)
  (values : secret.Secret (alloc.vec.Vec Std.I64))
  (sums : Array (Array Std.U64 4#usize) 2#usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, values1) => engine.gauss.sample_loop0_loop0.body bias sums
      iter1 values1)
    (iter, values)

/-- [moulin_majority_full::engine::gauss::sample]: loop body 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.gauss.sample_loop0.body
  (count : Std.Usize) (weights : alloc.vec.Vec Std.U64) (bias : Std.U64)
  (scan : engine.gauss.scan.Scan)
  (values : secret.Secret (alloc.vec.Vec Std.I64)) (first : Std.Usize) :
  Result (ControlFlow (engine.gauss.scan.Scan × (secret.Secret (alloc.vec.Vec
    Std.I64)) × Std.Usize) (secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  if first < count
  then
    let s := alloc.vec.Vec.deref weights
    let (sums, scan1) ← engine.gauss.limbs scan s
    let i ← count - first
    let now ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize 4#usize i
    let values1 ←
      engine.gauss.sample_loop0_loop0 { start := 0#usize, «end» := now } bias
        values sums
    let first1 ← first + now
    ok (cont (scan1, values1, first1))
  else ok (done values)

/-- [moulin_majority_full::engine::gauss::sample]: loop 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.gauss.sample_loop0
  (count : Std.Usize) (scan : engine.gauss.scan.Scan)
  (weights : alloc.vec.Vec Std.U64) (bias : Std.U64)
  (values : secret.Secret (alloc.vec.Vec Std.I64)) (first : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (scan1, values1, first1) => engine.gauss.sample_loop0.body count
      weights bias scan1 values1 first1)
    (scan, values, first)

/-- [moulin_majority_full::engine::gauss::sample]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.sample
  (streams : Array hash.Stream 4#usize) (gaussian : engine.widths.Gaussian)
  (count : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← engine.gauss.Gaussian.top gaussian
  let i1 ← 1#u64 <<< 62#i32
  massert (i < i1)
  let f ← hash.Four.new streams
  let scan ← engine.gauss.scan.Scan.new f
  let weights ← engine.gauss.Gaussian.weights gaussian
  let i2 ← engine.gauss.Gaussian.sum gaussian
  let bias ← i2 * engine.gauss.scan.BIAS
  let v := alloc.vec.Vec.with_capacity Std.I64 count
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  engine.gauss.sample_loop0 count scan weights bias values 0#usize

/-- [moulin_majority_full::engine::gauss::dither]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.dither
  (streams : Array hash.Stream 4#usize) (f : Std.Usize) (part : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let g ← engine.widths.shared_dither f part
  let i ← if part = 1#usize
          then fips.LEN_L
          else fips.LEN_K
  engine.gauss.sample streams g i

/-- [moulin_majority_full::engine::gauss::stream]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.stream
  (draws : engine.DrawKey) («name» : Str) (number : Std.Usize) (j : Std.Usize)
  :
  Result hash.Stream
  := do
  let i ← 1#usize <<< 14#i32
  massert (number < i)
  let i1 ← 4#usize * number
  let i2 ← i1 + j
  let i3 ← lift (UScalar.cast .U16 i2)
  engine.DrawKey.stream draws «name» i3

/-- [moulin_majority_full::engine::gauss::wide]: loop body 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.gauss.wide_loop.body
  (short : secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (values : secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.I128))) (secret.Secret (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) short
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let values1 ←
      secret.SecretVec.push I128.Insts.ZeroizeDefaultIsZeroes values i2
    ok (cont (iter1, values1))

/-- [moulin_majority_full::engine::gauss::wide]: loop 0:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.gauss.wide_loop
  (iter : core.ops.range.Range Std.Usize)
  (short : secret.Secret (alloc.vec.Vec Std.I64))
  (values : secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (secret.Secret (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, values1) => engine.gauss.wide_loop.body short iter1 values1)
    (iter, values)

/-- [moulin_majority_full::engine::gauss::wide]:
    Source: 'moulin/majority-full/src/engine/gauss.rs' -/
def _root_.moulin_majority_full.engine.gauss.wide
  (draws : engine.DrawKey) («name» : Str) (number : Std.Usize)
  (gaussian : engine.widths.Gaussian) (count : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I128))
  := do
  let s ← engine.gauss.stream draws «name» number 0#usize
  let s1 ← engine.gauss.stream draws «name» number 1#usize
  let s2 ← engine.gauss.stream draws «name» number 2#usize
  let s3 ← engine.gauss.stream draws «name» number 3#usize
  let short ←
    engine.gauss.sample (Array.make 4#usize [ s, s1, s2, s3 ]) gaussian count
  let v := alloc.vec.Vec.with_capacity Std.I128 count
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) short
  let i := alloc.vec.Vec.len v1
  engine.gauss.wide_loop { start := 0#usize, «end» := i } short values

/-- [moulin_majority_full::engine::widths::WIDE_MASK]
    Source: 'moulin/majority-full/src/engine/widths.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.engine.widths.WIDE_MASK : Result engine.widths.Gaussian :=
  engine.gauss.Gaussian.levels 13#usize

end moulin_majority_full
