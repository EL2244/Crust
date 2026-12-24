-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.GaussKey
import Rust.MoulinCore.Funs.GaussScan
import Rust.MoulinCore.Funs.GaussTables
import Rust.MoulinCore.Funs.Hash
import Rust.MoulinCore.Funs.Secret
import Rust.MoulinCore.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::gauss::widths::{impl core::clone::Clone for moulin_core::gauss::widths::Gaussian}::clone]:
    Source: 'moulin/core/src/gauss/widths.rs' -/
def _root_.moulin_core.gauss.widths.Gaussian.Insts.CoreCloneClone.clone
  (self : gauss.widths.Gaussian) : Result gauss.widths.Gaussian := do
  ok self

/-- Trait implementation: [moulin_core::gauss::widths::{impl core::clone::Clone for moulin_core::gauss::widths::Gaussian}]
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[reducible]
def _root_.moulin_core.gauss.widths.Gaussian.Insts.CoreCloneClone : core.clone.Clone
  gauss.widths.Gaussian := {
  clone := gauss.widths.Gaussian.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::gauss::widths::{impl core::marker::Copy for moulin_core::gauss::widths::Gaussian}]
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[reducible]
def _root_.moulin_core.gauss.widths.Gaussian.Insts.CoreMarkerCopy : core.marker.Copy
  gauss.widths.Gaussian := {
  cloneInst := gauss.widths.Gaussian.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::gauss::widths::{impl core::marker::StructuralPartialEq for moulin_core::gauss::widths::Gaussian}]
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[reducible]
def _root_.moulin_core.gauss.widths.Gaussian.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq gauss.widths.Gaussian := {
}

/-- [moulin_core::gauss::widths::{impl core::cmp::PartialEq<moulin_core::gauss::widths::Gaussian> for moulin_core::gauss::widths::Gaussian}::eq]:
    Source: 'moulin/core/src/gauss/widths.rs' -/
def _root_.moulin_core.gauss.widths.Gaussian.Insts.CoreCmpPartialEqGaussian.eq
  (self : gauss.widths.Gaussian) (other : gauss.widths.Gaussian) :
  Result Bool
  := do
  if self.extra = other.extra
  then ok (self.draws = other.draws)
  else ok false

/-- Trait implementation: [moulin_core::gauss::widths::{impl core::cmp::PartialEq<moulin_core::gauss::widths::Gaussian> for moulin_core::gauss::widths::Gaussian}]
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[reducible]
impl_def gauss.widths.Gaussian.Insts.CoreCmpPartialEqGaussian :
  core.cmp.PartialEq gauss.widths.Gaussian gauss.widths.Gaussian := {
  eq := gauss.widths.Gaussian.Insts.CoreCmpPartialEqGaussian.eq
  ne := core.cmp.PartialEq.ne.trait_default
    gauss.widths.Gaussian.Insts.CoreCmpPartialEqGaussian
}

/-- [moulin_core::gauss::widths::{impl core::cmp::Eq for moulin_core::gauss::widths::Gaussian}::assert_fields_are_eq]:
    Source: 'moulin/core/src/gauss/widths.rs' -/
def _root_.moulin_core.gauss.widths.Gaussian.Insts.CoreCmpEq.assert_fields_are_eq
  (self : gauss.widths.Gaussian) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::gauss::widths::{impl core::cmp::Eq for moulin_core::gauss::widths::Gaussian}]
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[reducible]
def _root_.moulin_core.gauss.widths.Gaussian.Insts.CoreCmpEq : core.cmp.Eq gauss.widths.Gaussian
  := {
  partialEqInst := gauss.widths.Gaussian.Insts.CoreCmpPartialEqGaussian
  assert_fields_are_eq :=
    gauss.widths.Gaussian.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::gauss::{moulin_core::gauss::widths::Gaussian}::levels]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.Gaussian.levels
  (draws : Std.Usize) : Result gauss.widths.Gaussian := do
  ok { draws, extra := 0#u64 }

/-- [moulin_core::gauss::widths::WIDE_MASK]
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.gauss.widths.WIDE_MASK : Result gauss.widths.Gaussian :=
  gauss.Gaussian.levels 13#usize

/-- [moulin_core::gauss::widths::MOST_F]
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.gauss.widths.MOST_F : Std.Usize := 63#usize

/-- [moulin_core::gauss::chain]: loop body 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.chain_loop.body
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

/-- [moulin_core::gauss::chain]: loop 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.chain_loop
  (weights : Array Std.U64 20#usize) (i : Std.Usize) :
  Result (Array Std.U64 20#usize)
  := do
  loop
    (fun (weights1, i1) => gauss.chain_loop.body weights1 i1)
    (weights, i)

/-- [moulin_core::gauss::chain]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.chain : Result (Array Std.U64 20#usize) := do
  let weights := Array.repeat 20#usize 1#u64
  gauss.chain_loop weights 1#usize

/-- [moulin_core::gauss::WEIGHTS]
    Source: 'moulin/core/src/gauss.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.gauss.WEIGHTS : Result (Array Std.U64 20#usize) := gauss.chain

/-- [moulin_core::gauss::widths::square]: loop body 0:
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.widths.square_loop.body
  (gaussian : gauss.widths.Gaussian) (sum : Std.U128) (i : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize) (Std.U64 × Std.U128))
  := do
  if i < gaussian.draws
  then
    let a ← gauss.WEIGHTS
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U128 i1)
    let a1 ← gauss.WEIGHTS
    let i3 ← Array.index_usize a1 i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 * i4
    let sum1 ← sum + i5
    let i6 ← i + 1#usize
    ok (cont (sum1, i6))
  else ok (done (gaussian.extra, sum))

/-- [moulin_core::gauss::widths::square]: loop 0:
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.widths.square_loop
  (gaussian : gauss.widths.Gaussian) (sum : Std.U128) (i : Std.Usize) :
  Result (Std.U64 × Std.U128)
  := do
  loop
    (fun (sum1, i1) => gauss.widths.square_loop.body gaussian sum1 i1)
    (sum, i)

/-- [moulin_core::gauss::widths::square]:
    Source: 'moulin/core/src/gauss/widths.rs' -/
def _root_.moulin_core.gauss.widths.square
  (gaussian : gauss.widths.Gaussian) : Result Std.U128 := do
  let (i, sum) ← gauss.widths.square_loop gaussian 0#u128 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← lift (UScalar.cast .U128 i)
  let i3 ← i1 * i2
  sum + i3

/-- [moulin_core::gauss::{moulin_core::gauss::widths::Gaussian}::plus]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.Gaussian.plus
  (draws : Std.Usize) (weight : Std.U64) : Result gauss.widths.Gaussian := do
  ok { draws, extra := weight }

/-- [moulin_core::gauss::widths::honest_majority_share]: loop body 0:
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.widths.honest_majority_share_loop0.body
  (share : Std.U128) (draws : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let g ← gauss.Gaussian.levels draws
  let i ← gauss.widths.square g
  if i > share
  then let draws1 ← draws - 1#usize
       ok (cont draws1)
  else ok (done draws)

/-- [moulin_core::gauss::widths::honest_majority_share]: loop 0:
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.widths.honest_majority_share_loop0
  (share : Std.U128) (draws : Std.Usize) : Result Std.Usize := do
  loop
    (fun draws1 => gauss.widths.honest_majority_share_loop0.body share draws1)
    draws

/-- [moulin_core::gauss::widths::honest_majority_share]: loop body 1:
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.widths.honest_majority_share_loop1.body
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

/-- [moulin_core::gauss::widths::honest_majority_share]: loop 1:
    Source: 'moulin/core/src/gauss/widths.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.widths.honest_majority_share_loop1
  (rest : Std.U128) (shift : Std.I64) (top : Std.U64) : Result Std.U64 := do
  loop
    (fun top1 => gauss.widths.honest_majority_share_loop1.body rest shift top1)
    top

/-- [moulin_core::gauss::widths::honest_majority_share]:
    Source: 'moulin/core/src/gauss/widths.rs' -/
def _root_.moulin_core.gauss.widths.honest_majority_share
  (whole : gauss.widths.Gaussian) (f : Std.Usize) :
  Result gauss.widths.Gaussian
  := do
  let i ← gauss.widths.square whole
  let i1 ← lift (UScalar.cast .U128 f)
  let i2 ← i + i1
  let i3 ← lift (UScalar.cast .U128 f)
  let i4 ← i3 + 1#u128
  let share ← i2 / i4
  let draws ← gauss.widths.honest_majority_share_loop0 share 20#usize
  let g ← gauss.Gaussian.levels draws
  let i5 ← gauss.widths.square g
  let rest ← share - i5
  let i6 ← lift (core.num.U128.leading_zeros rest)
  let i7 ← lift (UScalar.hcast .I64 i6)
  let i8 ← 128#i64 - i7
  let i9 ← i8 + 1#i64
  let i10 ← i9 / 2#i64
  let shift ← i10 - 10#i64
  massert (shift >= 0#i64)
  let top ← gauss.widths.honest_majority_share_loop1 rest shift 0#u64
  massert (top <= 1024#u64)
  let i11 ← top <<< shift
  gauss.Gaussian.plus draws i11

/-- [moulin_core::gauss::{moulin_core::gauss::widths::Gaussian}::weights]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.Gaussian.weights
  (self : gauss.widths.Gaussian) : Result (alloc.vec.Vec Std.U64) := do
  let a ← gauss.WEIGHTS
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a
      { «end» := self.draws }
  let weights ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  if self.extra != 0#u64
  then alloc.vec.Vec.push weights self.extra
  else ok weights

/-- [moulin_core::gauss::{moulin_core::gauss::widths::Gaussian}::sum]: loop body 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.Gaussian.sum_loop.body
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

/-- [moulin_core::gauss::{moulin_core::gauss::widths::Gaussian}::sum]: loop 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.Gaussian.sum_loop
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U64)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => gauss.Gaussian.sum_loop.body weights iter1 sum1)
    (iter, sum)

/-- [moulin_core::gauss::{moulin_core::gauss::widths::Gaussian}::sum]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.Gaussian.sum (self : gauss.widths.Gaussian) : Result Std.U64 := do
  let weights ← gauss.Gaussian.weights self
  let i := alloc.vec.Vec.len weights
  gauss.Gaussian.sum_loop { start := 0#usize, «end» := i } weights 0#u64

/-- [moulin_core::gauss::{moulin_core::gauss::widths::Gaussian}::top]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.Gaussian.top (self : gauss.widths.Gaussian) : Result Std.U64 := do
  let i ← gauss.Gaussian.sum self
  let s ← lift (Array.to_slice gauss.tables.WIDE)
  let i1 := Slice.len s
  let i2 ← lift (UScalar.cast .U64 i1)
  i * i2

/-- [moulin_core::gauss::stream]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.stream
  (draws : gauss.key.DrawKey) («name» : Str) (number : Std.Usize)
  (j : Std.Usize) :
  Result hash.Stream
  := do
  let i ← 1#usize <<< 14#i32
  massert (number < i)
  let i1 ← 4#usize * number
  let i2 ← i1 + j
  let i3 ← lift (UScalar.cast .U16 i2)
  gauss.key.DrawKey.stream draws «name» i3

/-- [moulin_core::gauss::plus]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.plus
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

/-- [moulin_core::gauss::limbs]: loop body 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.limbs_loop.body
  (weights : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (scan : gauss.scan.Scan) (low : Array Std.U64 4#usize)
  (high : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gauss.scan.Scan ×
    (Array Std.U64 4#usize) × (Array Std.U64 4#usize)) (gauss.scan.Scan ×
    (Array Std.U64 4#usize) × (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (scan, low, high))
  | some k =>
    let (drawn, scan1) ← gauss.scan.Scan.next scan
    let i ← Slice.index_usize weights k
    let i1 ← lift (UScalar.cast .U32 i)
    let low1 ← gauss.plus low drawn i1
    let i2 ← Slice.index_usize weights k
    let i3 ← i2 >>> 32#i32
    let i4 ← lift (UScalar.cast .U32 i3)
    let high1 ← gauss.plus high drawn i4
    ok (cont (iter1, scan1, low1, high1))

/-- [moulin_core::gauss::limbs]: loop 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.limbs_loop
  (iter : core.ops.range.Range Std.Usize) (scan : gauss.scan.Scan)
  (weights : Slice Std.U64) (low : Array Std.U64 4#usize)
  (high : Array Std.U64 4#usize) :
  Result (gauss.scan.Scan × (Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, scan1, low1, high1) => gauss.limbs_loop.body weights iter1
      scan1 low1 high1)
    (iter, scan, low, high)

/-- [moulin_core::gauss::limbs]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.limbs
  (scan : gauss.scan.Scan) (weights : Slice Std.U64) :
  Result ((Array (Array Std.U64 4#usize) 2#usize) × gauss.scan.Scan)
  := do
  let low := Array.repeat 4#usize 0#u64
  let high := Array.repeat 4#usize 0#u64
  let i := Slice.len weights
  let (scan1, low1, high1) ←
    gauss.limbs_loop { start := 0#usize, «end» := i } scan weights low high
  ok (Array.make 2#usize [ low1, high1 ], scan1)

/-- [moulin_core::gauss::sample]: loop body 1:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.sample_loop0_loop0.body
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

/-- [moulin_core::gauss::sample]: loop 1:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.sample_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bias : Std.U64)
  (values : secret.Secret (alloc.vec.Vec Std.I64))
  (sums : Array (Array Std.U64 4#usize) 2#usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, values1) => gauss.sample_loop0_loop0.body bias sums iter1
      values1)
    (iter, values)

/-- [moulin_core::gauss::sample]: loop body 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.sample_loop0.body
  (count : Std.Usize) (weights : alloc.vec.Vec Std.U64) (bias : Std.U64)
  (scan : gauss.scan.Scan) (values : secret.Secret (alloc.vec.Vec Std.I64))
  (first : Std.Usize) :
  Result (ControlFlow (gauss.scan.Scan × (secret.Secret (alloc.vec.Vec
    Std.I64)) × Std.Usize) (secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  if first < count
  then
    let s := alloc.vec.Vec.deref weights
    let (sums, scan1) ← gauss.limbs scan s
    let i ← count - first
    let now ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize 4#usize i
    let values1 ←
      gauss.sample_loop0_loop0 { start := 0#usize, «end» := now } bias values
        sums
    let first1 ← first + now
    ok (cont (scan1, values1, first1))
  else ok (done values)

/-- [moulin_core::gauss::sample]: loop 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.sample_loop0
  (count : Std.Usize) (scan : gauss.scan.Scan)
  (weights : alloc.vec.Vec Std.U64) (bias : Std.U64)
  (values : secret.Secret (alloc.vec.Vec Std.I64)) (first : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (scan1, values1, first1) => gauss.sample_loop0.body count weights bias
      scan1 values1 first1)
    (scan, values, first)

/-- [moulin_core::gauss::sample]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.sample
  (streams : Array hash.Stream 4#usize) (gaussian : gauss.widths.Gaussian)
  (count : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← gauss.Gaussian.top gaussian
  let i1 ← 1#u64 <<< 62#i32
  massert (i < i1)
  let f ← hash.Four.new streams
  let scan ← gauss.scan.Scan.new f
  let weights ← gauss.Gaussian.weights gaussian
  let i2 ← gauss.Gaussian.sum gaussian
  let bias ← i2 * gauss.scan.BIAS
  let v := alloc.vec.Vec.with_capacity Std.I64 count
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  gauss.sample_loop0 count scan weights bias values 0#usize

/-- [moulin_core::gauss::wide]: loop body 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.wide_loop.body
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
        (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) short
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let values1 ←
      secret.SecretVec.push I128.Insts.ZeroizeDefaultIsZeroes values i2
    ok (cont (iter1, values1))

/-- [moulin_core::gauss::wide]: loop 0:
    Source: 'moulin/core/src/gauss.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.wide_loop
  (iter : core.ops.range.Range Std.Usize)
  (short : secret.Secret (alloc.vec.Vec Std.I64))
  (values : secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (secret.Secret (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, values1) => gauss.wide_loop.body short iter1 values1)
    (iter, values)

/-- [moulin_core::gauss::wide]:
    Source: 'moulin/core/src/gauss.rs' -/
def _root_.moulin_core.gauss.wide
  (draws : gauss.key.DrawKey) («name» : Str) (number : Std.Usize)
  (gaussian : gauss.widths.Gaussian) (count : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I128))
  := do
  let s ← gauss.stream draws «name» number 0#usize
  let s1 ← gauss.stream draws «name» number 1#usize
  let s2 ← gauss.stream draws «name» number 2#usize
  let s3 ← gauss.stream draws «name» number 3#usize
  let short ←
    gauss.sample (Array.make 4#usize [ s, s1, s2, s3 ]) gaussian count
  let v := alloc.vec.Vec.with_capacity Std.I128 count
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) short
  let i := alloc.vec.Vec.len v1
  gauss.wide_loop { start := 0#usize, «end» := i } short values

end moulin_core
