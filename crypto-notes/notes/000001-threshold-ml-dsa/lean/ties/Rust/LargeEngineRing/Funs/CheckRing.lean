-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineRing.Types
import Rust.LargeEngineRing.Funs.Poly
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Single for X}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.Single.Blanket {X : Type} (coremarkerCopyInst1 :
  core.marker.Copy X) (zeroizeZeroizeInst1 : zeroize.Zeroize X) :
  check.ring.Single X := {
  coremarkerCopyInst := coremarkerCopyInst1
  zeroizeZeroizeInst := zeroizeZeroizeInst1
}

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Tensor for X}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.Tensor.Blanket {X : Type} (coremarkerCopyInst1 :
  core.marker.Copy X) (zeroizeZeroizeInst1 : zeroize.Zeroize X) :
  check.ring.Tensor X := {
  coremarkerCopyInst := coremarkerCopyInst1
  zeroizeZeroizeInst := zeroizeZeroizeInst1
}

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Summed for X}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.Summed.Blanket {X : Type} (zeroizeZeroizeInst1 : zeroize.Zeroize
  X) : check.ring.Summed X := {
  zeroizeZeroizeInst := zeroizeZeroizeInst1
}

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Grouped for X}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.Grouped.Blanket {X : Type} (zeroizeZeroizeInst1 :
  zeroize.Zeroize X) : check.ring.Grouped X := {
  zeroizeZeroizeInst := zeroizeZeroizeInst1
}

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Turned for X}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.Turned.Blanket {X : Type} (zeroizeZeroizeInst1 : zeroize.Zeroize
  X) : check.ring.Turned X := {
  zeroizeZeroizeInst := zeroizeZeroizeInst1
}

/-- [large_engine::check::ring::all]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.all (bit : Std.U64) : Result Std.U64 := do
  let i ← lift (bit &&& 1#u64)
  let i1 ← lift (core.num.U64.wrapping_sub 0#u64 i)
  core.hint.black_box i1

/-- [large_engine::check::ring::and]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.and
  (a : seed_engine.k.K) (m : Std.U64) : Result seed_engine.k.K := do
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (i &&& m)
  let i2 ← Array.index_usize a 1#usize
  let i3 ← lift (i2 &&& m)
  let i4 ← Array.index_usize a 2#usize
  let i5 ← lift (i4 &&& m)
  let i6 ← Array.index_usize a 3#usize
  let i7 ← lift (i6 &&& m)
  ok (Array.make 4#usize [ i1, i3, i5, i7 ])

/-- [large_engine::check::ring::double_bits]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.double_bits_loop.body
  {N : Std.Usize} (x : Array (Array Std.U64 N) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U64 N) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    N) 8#usize)) (Array (Array Std.U64 N) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize x 7#usize
    let i1 ← Array.index_usize a i
    let a1 ← Array.index_usize out 1#usize
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i2 ^^^ i1)
    let (a2, index_mut_back) ← Array.index_mut_usize out 1#usize
    let a3 ← Array.update a2 i i3
    let a4 ← Array.index_usize x 7#usize
    let i4 ← Array.index_usize a4 i
    let out1 := index_mut_back a3
    let a5 ← Array.index_usize out1 3#usize
    let i5 ← Array.index_usize a5 i
    let i6 ← lift (i5 ^^^ i4)
    let (a6, index_mut_back1) ← Array.index_mut_usize out1 3#usize
    let a7 ← Array.update a6 i i6
    let a8 ← Array.index_usize x 7#usize
    let i7 ← Array.index_usize a8 i
    let out2 := index_mut_back1 a7
    let a9 ← Array.index_usize out2 4#usize
    let i8 ← Array.index_usize a9 i
    let i9 ← lift (i8 ^^^ i7)
    let (a10, index_mut_back2) ← Array.index_mut_usize out2 4#usize
    let a11 ← Array.update a10 i i9
    let a12 := index_mut_back2 a11
    ok (cont (iter1, a12))

/-- [large_engine::check::ring::double_bits]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.double_bits_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U64 N) 8#usize) (out : Array (Array Std.U64 N) 8#usize)
  :
  Result (Array (Array Std.U64 N) 8#usize)
  := do
  loop
    (fun (iter1, out1) => check.ring.double_bits_loop.body x iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::double_bits]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.double_bits
  {N : Std.Usize} (x : Array (Array Std.U64 N) 8#usize) :
  Result (Array (Array Std.U64 N) 8#usize)
  := do
  let a ← Array.index_usize x 7#usize
  let a1 ← Array.index_usize x 0#usize
  let a2 ← Array.index_usize x 1#usize
  let a3 ← Array.index_usize x 2#usize
  let a4 ← Array.index_usize x 3#usize
  let a5 ← Array.index_usize x 4#usize
  let a6 ← Array.index_usize x 5#usize
  let a7 ← Array.index_usize x 6#usize
  check.ring.double_bits_loop { start := 0#usize, «end» := N } x
    (Array.make 8#usize [ a, a1, a2, a3, a4, a5, a6, a7 ])

/-- [large_engine::check::ring::window]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.window_loop.body
  (x : Array Std.U64 9#usize) (w : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← w + k
    let i1 ← Array.index_usize x i
    let i2 ← i1 >>> s
    let i3 ← w + k
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize x i4
    let i6 ← i5 <<< 1#i32
    let i7 ← 63#usize - s
    let i8 ← i6 <<< i7
    let i9 ← lift (i2 ||| i8)
    let a ← Array.update out k i9
    ok (cont (iter1, a))

/-- [large_engine::check::ring::window]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.window_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 9#usize)
  (out : Array Std.U64 4#usize) (w : Std.Usize) (s : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => check.ring.window_loop.body x w s iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::window]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.window
  (x : Array Std.U64 9#usize) (i : Std.Usize) (period : Std.Usize) :
  Result seed_engine.k.K
  := do
  let out := Array.repeat 4#usize 0#u64
  let w ← i / 64#usize
  let s ← i % 64#usize
  let i1 ← period / 64#usize
  let out1 ← check.ring.window_loop { start := 0#usize, «end» := i1 } x out w s
  ok out1

/-- [large_engine::check::ring::spaced]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.spaced_loop.body
  (plane : Slice Std.U64) («from» : Std.Usize) (first : Std.Usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let i1 ← step * i
    let i2 ← first + i1
    let i3 ← «from» + i
    let i4 ← base.Bit.Insts.Large_engineBaseBaseU64.get plane i3
    let s1 ← base.Bit.Insts.Large_engineBaseBaseU64.put s i2 i4
    let out1 := to_slice_mut_back s1
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::spaced]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.spaced_loop
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U64)
  («from» : Std.Usize) (first : Std.Usize) (step : Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => check.ring.spaced_loop.body plane «from» first step
      iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::spaced]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.spaced
  (plane : Slice Std.U64) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize) :
  Result seed_engine.k.K
  := do
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    if step = 1#usize
    then
      do
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let s1 ←
        base.Bit.Insts.Large_engineBaseBaseU64.add_lanes s first plane «from»
          count
      ok (to_slice_mut_back s1)
    else ok out
  let i ← if step = 1#usize
          then ok 0#usize
          else ok count
  let out2 ←
    check.ring.spaced_loop { start := 0#usize, «end» := i } plane «from» first
      step out1
  ok out2

/-- [large_engine::check::ring::add_and]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.add_and_loop.body
  (y : Array (Array Std.U64 9#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array seed_engine.k.K 8#usize)
  (x : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize) × seed_engine.k.K) (Array seed_engine.k.K
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let k ← Array.index_usize out d
    let i ← Array.index_usize x 0#usize
    let a ← Array.index_usize y d
    let i1 ← Array.index_usize a 0#usize
    let i2 ← lift (i &&& i1)
    let i3 ← Array.index_usize x 1#usize
    let a1 ← Array.index_usize y d
    let i4 ← Array.index_usize a1 1#usize
    let i5 ← lift (i3 &&& i4)
    let i6 ← Array.index_usize x 2#usize
    let a2 ← Array.index_usize y d
    let i7 ← Array.index_usize a2 2#usize
    let i8 ← lift (i6 &&& i7)
    let i9 ← Array.index_usize x 3#usize
    let a3 ← Array.index_usize y d
    let i10 ← Array.index_usize a3 3#usize
    let i11 ← lift (i9 &&& i10)
    let k1 ← seed_engine.k.K.plus k (Array.make 4#usize [ i2, i5, i8, i11 ])
    let a4 ← Array.update out d k1
    ok (cont (iter1, a4, x))

/-- [large_engine::check::ring::add_and]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.add_and_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array seed_engine.k.K 8#usize)
  (x : seed_engine.k.K) (y : Array (Array Std.U64 9#usize) 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, out1, x1) => check.ring.add_and_loop.body y iter1 out1 x1)
    (iter, out, x)

/-- [large_engine::check::ring::add_and]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.add_and
  (out : Array seed_engine.k.K 8#usize) (x : seed_engine.k.K)
  (y : Array (Array Std.U64 9#usize) 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  check.ring.add_and_loop { start := 0#usize, «end» := 8#usize } out x y

/-- [large_engine::check::ring::add_windows]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.add_windows_loop.body
  (x : Array (Array Std.U64 9#usize) 8#usize) (i : Std.Usize)
  (period : Std.Usize) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some d =>
    let k ← Array.index_usize «to» d
    let a ← Array.index_usize x d
    let k1 ← check.ring.window a i period
    let k2 ← check.ring.and k1 m
    let k3 ← seed_engine.k.K.plus k k2
    let a1 ← Array.update «to» d k3
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::add_windows]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.add_windows_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize)
  (x : Array (Array Std.U64 9#usize) 8#usize) (i : Std.Usize)
  (period : Std.Usize) (m : Std.U64) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, to1) => check.ring.add_windows_loop.body x i period m iter1
      to1)
    (iter, «to»)

/-- [large_engine::check::ring::add_windows]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.add_windows
  («to» : Array seed_engine.k.K 8#usize)
  (x : Array (Array Std.U64 9#usize) 8#usize) (i : Std.Usize)
  (period : Std.Usize) (m : Std.U64) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  check.ring.add_windows_loop { start := 0#usize, «end» := 8#usize } «to» x i
    period m

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run_at]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_at_loop.body
  (run1 : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (i : Std.Usize) (period : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let a ← Array.index_usize run1 0#usize
    let a1 ← Array.index_usize a d
    let k ← check.ring.window a1 i period
    let a2 ← Array.update out d k
    ok (cont (iter1, a2))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run_at]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_at_loop
  (iter : core.ops.range.Range Std.Usize)
  (run1 : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (i : Std.Usize) (period : Std.Usize) (out : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_at_loop.body
      run1 i period iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run_at]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_at
  (run1 : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (i : Std.Usize) (period : Std.Usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  let out := Array.repeat 8#usize seed_engine.k.K.ZERO
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_at_loop
    { start := 0#usize, «end» := 8#usize } run1 i period out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_run]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_run_loop.body
  (run1 : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (i : Std.Usize) (period : Std.Usize) (point : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let a ← Array.index_usize run1 c
    let i1 ← Array.index_usize point c
    let i2 ← check.ring.all i1
    let to1 ← check.ring.add_windows «to» a i period i2
    ok (cont (iter1, to1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_run]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_run_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize)
  (run1 : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (i : Std.Usize) (period : Std.Usize) (point : Array Std.U64 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_run_loop.body
      run1 i period point iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_run]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_run
  («to» : Array seed_engine.k.K 8#usize)
  (run1 : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (i : Std.Usize) (period : Std.Usize) (point : Array Std.U64 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_run_loop
    { start := 0#usize, «end» := 8#usize } «to» run1 i period point

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop0.body
  (x : base.Planes base.Bit Std.U64) («from» : Std.Usize) (period : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 9#usize) 8#usize) 8#usize)) (Array (Array (Array Std.U64 9#usize)
    8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (a, index_mut_back) ← Array.index_mut_usize out 0#usize
    let (a1, index_mut_back1) ← Array.index_mut_usize a c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let s1 ← base.Planes.plane base.Bit.Insts.Large_engineBaseBaseU64 x c
    let s2 ←
      base.Bit.Insts.Large_engineBaseBaseU64.add_lanes s 0#usize s1 «from»
        period
    let a2 := to_slice_mut_back s2
    let a3 := index_mut_back1 a2
    let out1 := index_mut_back a3
    let (a4, index_mut_back2) ← Array.index_mut_usize out1 0#usize
    let (a5, index_mut_back3) ← Array.index_mut_usize a4 c
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a5)
    let s4 ← base.Planes.plane base.Bit.Insts.Large_engineBaseBaseU64 x c
    let s5 ←
      base.Bit.Insts.Large_engineBaseBaseU64.add_lanes s3 period s4 «from»
        period
    let a6 := to_slice_mut_back1 s5
    let a7 := index_mut_back3 a6
    let a8 := index_mut_back2 a7
    ok (cont (iter1, a8))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop0
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes base.Bit Std.U64)
  («from» : Std.Usize) (period : Std.Usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop0.body
      x «from» period iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 9#usize) 8#usize) 8#usize)) (Array (Array (Array Std.U64 9#usize)
    8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c - 1#usize
    let a ← Array.index_usize out i
    let a1 ← check.ring.double_bits a
    let a2 ← Array.update out c a1
    ok (cont (iter1, a2))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop1.body
      iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::run]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run
  (x : base.Planes base.Bit Std.U64) («from» : Std.Usize) (period : Std.Usize)
  :
  Result (Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  := do
  let a := Array.repeat 9#usize 0#u64
  let a1 := Array.repeat 8#usize a
  let out := Array.repeat 8#usize a1
  let out1 ←
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop0
      { start := 0#usize, «end» := 8#usize } x «from» period out
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_loop1
    { start := 1#usize, «end» := 8#usize } out1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_scaled_by]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_scaled_by_loop.body
  (a : seed_engine.k.K) (b : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.Wide 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.Wide 8#usize)) (Array seed_engine.k.Wide 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let (w, index_mut_back) ← Array.index_mut_usize «to» c
    let k ← Array.index_usize b c
    let w1 ← seed_engine.k.Wide.add_product w a k
    let a1 := index_mut_back w1
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_scaled_by]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_scaled_by_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.Wide 8#usize) (a : seed_engine.k.K)
  (b : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.Wide 8#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_scaled_by_loop.body
      a b iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_scaled_by]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_scaled_by
  («to» : Array seed_engine.k.Wide 8#usize) (a : seed_engine.k.K)
  (b : Array seed_engine.k.K 8#usize) (_ : Unit) :
  Result ((Array seed_engine.k.Wide 8#usize) × Unit)
  := do
  let to1 ←
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_scaled_by_loop
      { start := 0#usize, «end» := 8#usize } «to» a b
  ok (to1, ())

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_group
  («to» : Array seed_engine.k.Wide 8#usize) (a : seed_engine.k.K)
  (x : Array seed_engine.k.K 8#usize) (_ : Unit) :
  Result ((Array seed_engine.k.Wide 8#usize) × Unit)
  := do
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_scaled_by
    «to» a x ()

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::product]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.product_loop.body
  (x : Array seed_engine.k.K 8#usize)
  (y : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array seed_engine.k.K 8#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let k ← Array.index_usize x c
    let a ← Array.index_usize y c
    let out1 ← check.ring.add_and out k a
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::product]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.product_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array seed_engine.k.K 8#usize)
  (y : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (out : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.product_loop.body
      x y iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::product]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.product
  (x : Array seed_engine.k.K 8#usize)
  (y : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  (out : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  let out1 := Array.repeat 8#usize seed_engine.k.K.ZERO
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.product_loop
    { start := 0#usize, «end» := 8#usize } x y out1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::turns]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop0.body
  (x : Array seed_engine.k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 9#usize) 8#usize) 8#usize)) (Array (Array (Array Std.U64 9#usize)
    8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (a, index_mut_back) ← Array.index_mut_usize out 0#usize
    let (a1, index_mut_back1) ← Array.index_mut_usize a c
    let (s, index_mut_back2) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a1
        { «end» := 4#usize }
    let k ← Array.index_usize x c
    let s1 ← lift (Array.to_slice k)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let a2 := index_mut_back2 s2
    let a3 := index_mut_back1 a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::turns]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array seed_engine.k.K 8#usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop0.body
      x iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::turns]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 9#usize) 8#usize) 8#usize)) (Array (Array (Array Std.U64 9#usize)
    8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c - 1#usize
    let a ← Array.index_usize out i
    let a1 ← check.ring.double_bits a
    let a2 ← Array.update out c a1
    ok (cont (iter1, a2))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::turns]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize) :
  Result (Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop1.body
      iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::turns]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns
  (x : Array seed_engine.k.K 8#usize) :
  Result (Array (Array (Array Std.U64 9#usize) 8#usize) 8#usize)
  := do
  let a := Array.repeat 9#usize 0#u64
  let a1 := Array.repeat 8#usize a
  let out := Array.repeat 8#usize a1
  let out1 ←
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop0
      { start := 0#usize, «end» := 8#usize } x out
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns_loop1
    { start := 1#usize, «end» := 8#usize } out1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::point]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.point_loop.body
  (x : Array seed_engine.k.K 8#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let k ← Array.index_usize x c
    let s ← lift (Array.to_slice k)
    let i ← base.Bit.Insts.Large_engineBaseBaseU64.get s t
    let a ← Array.update out c i
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::point]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.point_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array seed_engine.k.K 8#usize)
  (t : Std.Usize) (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.point_loop.body
      x t iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::point]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.point
  (x : Array seed_engine.k.K 8#usize) (t : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.point_loop
    { start := 0#usize, «end» := 8#usize } x t out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::whole]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.whole
  (x : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  ok x

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::group]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.group_loop.body
  (x : base.Planes base.Bit Std.U64) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array seed_engine.k.K 8#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let s ← base.Planes.plane base.Bit.Insts.Large_engineBaseBaseU64 x c
    let k ← check.ring.spaced s «from» count first step
    let a ← Array.update out c k
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::group]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.group_loop
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes base.Bit Std.U64)
  («from» : Std.Usize) (count : Std.Usize) (first : Std.Usize)
  (step : Std.Usize) (out : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.group_loop.body
      x «from» count first step iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.group
  (x : base.Planes base.Bit Std.U64) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize) (i : Std.Usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  let out := Array.repeat 8#usize seed_engine.k.K.ZERO
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.group_loop
    { start := 0#usize, «end» := 8#usize } x «from» count first step out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_outer]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_outer_loop.body
  (a : seed_engine.k.K) (point : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let k ← Array.index_usize «to» c
    let i ← Array.index_usize point c
    let i1 ← check.ring.all i
    let k1 ← check.ring.and a i1
    let k2 ← seed_engine.k.K.plus k k1
    let a1 ← Array.update «to» c k2
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_outer]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_outer_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize) (a : seed_engine.k.K)
  (point : Array Std.U64 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_outer_loop.body
      a point iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_outer]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_outer
  («to» : Array seed_engine.k.K 8#usize) (a : seed_engine.k.K)
  (point : Array Std.U64 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_outer_loop
    { start := 0#usize, «end» := 8#usize } «to» a point

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::take]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.take_loop.body
  («from» : Array seed_engine.k.Wide 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array seed_engine.k.K 8#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let w ← Array.index_usize «from» c
    let k ← seed_engine.k.Wide.reduce w
    let a ← Array.update out c k
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::take]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.take_loop
  (iter : core.ops.range.Range Std.Usize)
  («from» : Array seed_engine.k.Wide 8#usize)
  (out : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.take_loop.body
      «from» iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::take]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.take
  («from» : Array seed_engine.k.Wide 8#usize) :
  Result ((Array seed_engine.k.K 8#usize) × (Array seed_engine.k.Wide 8#usize))
  := do
  let out := Array.repeat 8#usize seed_engine.k.K.ZERO
  let out1 ←
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.take_loop
      { start := 0#usize, «end» := 8#usize } «from» out
  let from1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.Wide.Insts.ZeroizeDefaultIsZeroes) «from»
  ok (out1, from1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::total]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.total_loop.body
  (each : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let k ← Array.index_usize each c
    let out1 ← seed_engine.k.K.plus out k
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::total]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.total_loop
  (iter : core.ops.range.Range Std.Usize)
  (each : Array seed_engine.k.K 8#usize) (out : seed_engine.k.K) :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.total_loop.body
      each iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::total]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.total
  («from» : Array seed_engine.k.Wide 8#usize) :
  Result (seed_engine.k.K × (Array seed_engine.k.Wide 8#usize))
  := do
  let (each, from1) ←
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.take
      «from»
  let out ←
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.total_loop
      { start := 0#usize, «end» := 8#usize } each seed_engine.k.K.ZERO
  ok (out, from1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_lanewise]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_lanewise_loop.body
  (a : Array seed_engine.k.K 8#usize) (b : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.Wide 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.Wide 8#usize)) (Array seed_engine.k.Wide 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let (w, index_mut_back) ← Array.index_mut_usize «to» c
    let k ← Array.index_usize a c
    let k1 ← Array.index_usize b c
    let w1 ← seed_engine.k.Wide.add_product w k k1
    let a1 := index_mut_back w1
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_lanewise]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_lanewise_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.Wide 8#usize) (a : Array seed_engine.k.K 8#usize)
  (b : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.Wide 8#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_lanewise_loop.body
      a b iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_lanewise]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_lanewise
  («to» : Array seed_engine.k.Wide 8#usize) (a : Array seed_engine.k.K 8#usize)
  (b : Array seed_engine.k.K 8#usize) (_ : Unit) :
  Result ((Array seed_engine.k.Wide 8#usize) × Unit)
  := do
  let to1 ←
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_lanewise_loop
      { start := 0#usize, «end» := 8#usize } «to» a b
  ok (to1, ())

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::sum]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.sum
  : Result (Array seed_engine.k.Wide 8#usize) := do
  let w ← seed_engine.k.Wide.Insts.CoreDefaultDefault.default
  ok (Array.repeat 8#usize w)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::shift]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.shift
  (a : Array seed_engine.k.K 8#usize) (t : Std.Usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  let i ← t % 64#usize
  let i1 ← t / 64#usize
  let a1 := seed_engine.k.K.ZERO
  let i2 ← 1#u64 <<< i
  let a2 ← Array.update a1 i1 i2
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let a3 := Array.repeat 8#usize a2
  let s1 ← lift (Array.to_slice a3)
  let s2 ← seed_engine.k.times_each s s1
  ok (to_slice_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_to]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_to_loop.body
  (a : Array seed_engine.k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let k ← Array.index_usize «to» c
    let k1 ← Array.index_usize a c
    let k2 ← seed_engine.k.K.plus k k1
    let a1 ← Array.update «to» c k2
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_to]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_to_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array seed_engine.k.K 8#usize) (a : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_to_loop.body
      a iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_to]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_to
  («to» : Array seed_engine.k.K 8#usize) (a : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_to_loop
    { start := 0#usize, «end» := 8#usize } «to» a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::set_lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.set_lane
  («to» : Array seed_engine.k.K 8#usize) (c : Std.Usize) (a : seed_engine.k.K)
  :
  Result (Array seed_engine.k.K 8#usize)
  := do
  Array.update «to» c a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.lane
  (a : Array seed_engine.k.K 8#usize) (c : Std.Usize) :
  Result seed_engine.k.K
  := do
  Array.index_usize a c

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::powers]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.powers
  : Result (Array seed_engine.k.K 8#usize) := do
  let s ← seed_engine.small.Small.of 16#usize
  seed_engine.k.K.powers s

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::write]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.write
  (plane : Slice Std.U64) («at» : Std.Usize) (a : seed_engine.k.K) :
  Result (Slice Std.U64)
  := do
  let s ← lift (Array.to_slice a)
  base.Bit.Insts.Large_engineBaseBaseU64.add_lanes plane «at» s 0#usize
    256#usize

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::read]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.read
  (plane : Slice Std.U64) («at» : Std.Usize) : Result seed_engine.k.K := do
  let a := seed_engine.k.K.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let s1 ←
    base.Bit.Insts.Large_engineBaseBaseU64.add_lanes s 0#usize plane «at»
      256#usize
  let a1 := to_slice_mut_back s1
  ok a1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::is_node]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.is_node
  (a : seed_engine.k.K) : Result Bool := do
  let i ← Array.index_usize a 0#usize
  if i < 16#u64
  then
    let i1 ← Array.index_usize a 1#usize
    let i2 ← Array.index_usize a 2#usize
    let i3 ← lift (i1 ||| i2)
    let i4 ← Array.index_usize a 3#usize
    let i5 ← lift (i3 ||| i4)
    ok (i5 = 0#u64)
  else ok false

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::node]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.node
  (m : Std.Usize) : Result seed_engine.k.K := do
  seed_engine.k.K.node m

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::draw_one]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.draw_one
  (s : mldsa.keccak.Stream) :
  Result (seed_engine.k.K × mldsa.keccak.Stream)
  := do
  seed_engine.k.K.draw s

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::invert]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.invert
  (a : seed_engine.k.K) : Result seed_engine.k.K := do
  seed_engine.k.K.inverse a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::add_value]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_value
  («to» : seed_engine.k.K) (a : seed_engine.k.K) (s : Std.U64) :
  Result seed_engine.k.K
  := do
  let i ← check.ring.all s
  let k ← check.ring.and a i
  seed_engine.k.K.plus «to» k

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::times]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.times
  (a : seed_engine.k.K) (b : seed_engine.k.K) : Result seed_engine.k.K := do
  seed_engine.k.K.times a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::plus]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.plus
  (a : seed_engine.k.K) (b : seed_engine.k.K) : Result seed_engine.k.K := do
  seed_engine.k.K.plus a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::room]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.room
  : Result Unit := do
  ok ()

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::NONE]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.NONE
  : Array seed_engine.k.K 8#usize :=
  Array.repeat 8#usize seed_engine.k.K.ZERO

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}::ZERO]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.ZERO
  : seed_engine.k.K :=
  seed_engine.k.K.ZERO

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::k::K, [seed_engine::k::K; 8usize], [seed_engine::k::Wide; 8usize], [seed_engine::k::K; 8usize], [[[u64; 9usize]; 8usize]; 8usize], (), u64> for large_engine::base::Bit}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
  : check.ring.Check base.Bit seed_engine.k.K (Array seed_engine.k.K 8#usize)
  (Array seed_engine.k.Wide 8#usize) (Array seed_engine.k.K 8#usize) (Array
  (Array (Array Std.U64 9#usize) 8#usize) 8#usize) Unit Std.U64 := {
  ZERO := ok
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.ZERO
  NONE := ok
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.NONE
  baseHeldInst := base.Bit.Insts.Large_engineBaseHeldU64
  SingleInst := check.ring.Single.Blanket seed_engine.k.K.Insts.CoreMarkerCopy
    (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
  TensorInst := check.ring.Tensor.Blanket (Array.Insts.CoreMarkerCopy 8#usize
    seed_engine.k.K.Insts.CoreMarkerCopy) (Array.Insts.ZeroizeZeroize 8#usize
    (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
  SummedInst := check.ring.Summed.Blanket (Array.Insts.ZeroizeZeroize 8#usize
    (zeroize.Zeroize.Blanket seed_engine.k.Wide.Insts.ZeroizeDefaultIsZeroes))
  GroupedInst := check.ring.Grouped.Blanket (Array.Insts.ZeroizeZeroize 8#usize
    (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
  TurnedInst := check.ring.Turned.Blanket (Array.Insts.ZeroizeZeroize 8#usize
    (Array.Insts.ZeroizeZeroize 8#usize (Array.Insts.ZeroizeZeroize 9#usize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))))
  room :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.room
  plus :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.plus
  times :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.times
  add_value :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_value
  invert :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.invert
  draw_one :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.draw_one
  node :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.node
  is_node :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.is_node
  read :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.read
  write :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.write
  powers :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.powers
  lane :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.lane
  set_lane :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.set_lane
  add_to :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_to
  shift :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.shift
  sum :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.sum
  add_lanewise :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_lanewise
  add_scaled_by :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_scaled_by
  take :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.take
  total :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.total
  add_outer :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_outer
  group :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.group
  whole :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.whole
  point :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.point
  turns :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.turns
  product :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.product
  add_group :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_group
  run :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run
  add_run :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.add_run
  run_at :=
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.run_at
}

/-- [large_engine::check::ring::SPARSE]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible] def _root_.large_engine.check.ring.SPARSE : Std.Usize := 48#usize

/-- [large_engine::check::ring::double]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.double
  {W : Type} (polyWordInst : poly.Word W) (x : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  let t ← polyWordInst.coredefaultDefaultInst.default
  let t1 ← Array.index_usize x 7#usize
  let top ← polyWordInst.sub t t1
  let t2 ← Array.index_usize x 0#usize
  let t3 ← polyWordInst.add t2 top
  let t4 ← Array.index_usize x 1#usize
  let t5 ← Array.index_usize x 2#usize
  let t6 ← polyWordInst.add t5 top
  let t7 ← Array.index_usize x 3#usize
  let t8 ← polyWordInst.add t7 top
  let t9 ← Array.index_usize x 4#usize
  let t10 ← Array.index_usize x 5#usize
  let t11 ← Array.index_usize x 6#usize
  ok (Array.make 8#usize [ top, t3, t4, t6, t8, t9, t10, t11 ])

/-- [large_engine::check::ring::turned]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.turned_loop.body
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (poly.eight.Lanes W))) (alloc.vec.Vec (poly.eight.Lanes W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (poly.eight.Lanes W)) out i
    let next ← check.ring.double polyWordInst l
    let out1 ← alloc.vec.Vec.push out next
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::turned]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.turned_loop
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes W)) :
  Result (alloc.vec.Vec (poly.eight.Lanes W))
  := do
  loop
    (fun (iter1, out1) => check.ring.turned_loop.body polyWordInst iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::turned]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.turned
  {W : Type} (polyWordInst : poly.Word W)
  (out : alloc.vec.Vec (poly.eight.Lanes W)) :
  Result (alloc.vec.Vec (poly.eight.Lanes W))
  := do
  let i := alloc.vec.Vec.len out
  let i1 ← 7#usize * i
  check.ring.turned_loop polyWordInst { start := 0#usize, «end» := i1 } out

/-- [large_engine::check::ring::lanes]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.lanes_loop.body
  {W : Type} (polyWordInst : poly.Word W) (point : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 8#usize))
    (Array W 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize point c
    let t ← polyWordInst.of i
    let a ← Array.update out c t
    ok (cont (iter1, a))

/-- [large_engine::check::ring::lanes]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.lanes_loop
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (point : Array Std.U64 8#usize)
  (out : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, out1) => check.ring.lanes_loop.body polyWordInst point iter1
      out1)
    (iter, out)

/-- [large_engine::check::ring::lanes]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.lanes
  {W : Type} (polyWordInst : poly.Word W) (point : Array Std.U64 8#usize) :
  Result (poly.eight.Lanes W)
  := do
  let t ← polyWordInst.coredefaultDefaultInst.default
  let out := Array.repeat 8#usize t
  let out1 ←
    check.ring.lanes_loop polyWordInst { start := 0#usize, «end» := 8#usize }
      point out
  ok out1

/-- [large_engine::check::ring::copies]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.copies_loop.body
  {W : Type} (polyWordInst : poly.Word W) (a : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes W) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes W) 256#usize)) (Array (poly.eight.Lanes W) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let t ← Array.index_usize a i
    let a1 := Array.repeat 8#usize t
    let a2 ← Array.update «to» i a1
    ok (cont (iter1, a2))

/-- [large_engine::check::ring::copies]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.copies_loop
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes W) 256#usize) (a : Array W 256#usize) :
  Result (Array (poly.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, to1) => check.ring.copies_loop.body polyWordInst a iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::copies]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.copies
  {W : Type} (polyWordInst : poly.Word W)
  («to» : Array (poly.eight.Lanes W) 256#usize) (a : Array W 256#usize) :
  Result (Array (poly.eight.Lanes W) 256#usize)
  := do
  check.ring.copies_loop polyWordInst { start := 0#usize, «end» := 256#usize }
    «to» a

/-- [large_engine::check::ring::add_point]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.add_point_loop.body
  {W : Type} (polyWordInst : poly.Word W) (a : Array W 256#usize)
  (point : poly.eight.Lanes W) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (poly.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (poly.eight.Lanes W))) (Slice (poly.eight.Lanes W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let l ← Slice.index_usize «to» i
    let t ← Array.index_usize a i
    let a1 := Array.repeat 8#usize t
    let l1 ←
      poly.eight.Lanes.Insts.Large_enginePolyWord.mul polyWordInst point a1
    let l2 ← poly.eight.Lanes.Insts.Large_enginePolyWord.add polyWordInst l l1
    let s ← Slice.update «to» i l2
    ok (cont (iter1, s))

/-- [large_engine::check::ring::add_point]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.add_point_loop
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice (poly.eight.Lanes W))
  (a : Array W 256#usize) (point : poly.eight.Lanes W) :
  Result (Slice (poly.eight.Lanes W))
  := do
  loop
    (fun (iter1, to1) => check.ring.add_point_loop.body polyWordInst a point
      iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::add_point]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.add_point
  {W : Type} (polyWordInst : poly.Word W) («to» : Slice (poly.eight.Lanes W))
  (a : Array W 256#usize) (point : poly.eight.Lanes W) :
  Result (Slice (poly.eight.Lanes W))
  := do
  check.ring.add_point_loop polyWordInst
    { start := 0#usize, «end» := 256#usize } «to» a point

/-- [large_engine::check::ring::lay]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.lay_loop.body
  {W : Type} (c : Std.Usize) (values : Slice W) (first : Std.Usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (poly.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (poly.eight.Lanes W))) (Slice (poly.eight.Lanes W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let t ← Slice.index_usize values i
    let i1 ← step * i
    let i2 ← first + i1
    let (l, index_mut_back) ← Slice.index_mut_usize «to» i2
    let a ← Array.update l c t
    let s := index_mut_back a
    ok (cont (iter1, s))

/-- [large_engine::check::ring::lay]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.lay_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (poly.eight.Lanes W)) (c : Std.Usize) (values : Slice W)
  (first : Std.Usize) (step : Std.Usize) :
  Result (Slice (poly.eight.Lanes W))
  := do
  loop
    (fun (iter1, to1) => check.ring.lay_loop.body c values first step iter1
      to1)
    (iter, «to»)

/-- [large_engine::check::ring::lay]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.lay
  {W : Type} (polyWordInst : poly.Word W) («to» : Slice (poly.eight.Lanes W))
  (c : Std.Usize) (values : Slice W) (first : Std.Usize) (step : Std.Usize) :
  Result (Slice (poly.eight.Lanes W))
  := do
  let i := Slice.len values
  check.ring.lay_loop { start := 0#usize, «end» := i } «to» c values first step

/-- [large_engine::check::ring::lay_twice]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.lay_twice_loop.body
  {W : Type} (polyWordInst : poly.Word W) (c : Std.Usize) (values : Slice W)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice (poly.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (poly.eight.Lanes W))) (Slice (poly.eight.Lanes W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let t ← Slice.index_usize values i
    let (l, index_mut_back) ← Slice.index_mut_usize «to» i
    let a ← Array.update l c t
    let t1 ← polyWordInst.coredefaultDefaultInst.default
    let t2 ← Slice.index_usize values i
    let t3 ← polyWordInst.sub t1 t2
    let i1 := Slice.len values
    let i2 ← i1 + i
    let to1 := index_mut_back a
    let (l1, index_mut_back1) ← Slice.index_mut_usize to1 i2
    let a1 ← Array.update l1 c t3
    let s := index_mut_back1 a1
    ok (cont (iter1, s))

/-- [large_engine::check::ring::lay_twice]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.lay_twice_loop
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice (poly.eight.Lanes W))
  (c : Std.Usize) (values : Slice W) :
  Result (Slice (poly.eight.Lanes W))
  := do
  loop
    (fun (iter1, to1) => check.ring.lay_twice_loop.body polyWordInst c values
      iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::lay_twice]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.lay_twice
  {W : Type} (polyWordInst : poly.Word W) («to» : Slice (poly.eight.Lanes W))
  (c : Std.Usize) (values : Slice W) :
  Result (Slice (poly.eight.Lanes W))
  := do
  let i := Slice.len values
  check.ring.lay_twice_loop polyWordInst { start := 0#usize, «end» := i } «to»
    c values

/-- [large_engine::check::ring::add_turns]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.add_turns_loop.body
  {W : Type} (polyWordInst : poly.Word W) (turns : Slice (poly.eight.Lanes W))
  («at» : Std.Usize) (step : Std.Usize)
  («by» : Array (poly.eight.Lanes W) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : poly.eight.Lanes W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W))
    (poly.eight.Lanes W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← step * c
    let i1 ← i + «at»
    let l ← Slice.index_usize turns i1
    let l1 ← Array.index_usize «by» c
    let l2 ← poly.eight.Lanes.Insts.Large_enginePolyWord.mul polyWordInst l l1
    let sum1 ←
      poly.eight.Lanes.Insts.Large_enginePolyWord.add polyWordInst sum l2
    ok (cont (iter1, sum1))

/-- [large_engine::check::ring::add_turns]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.add_turns_loop
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (sum : poly.eight.Lanes W)
  (turns : Slice (poly.eight.Lanes W)) («at» : Std.Usize) (step : Std.Usize)
  («by» : Array (poly.eight.Lanes W) 8#usize) :
  Result (poly.eight.Lanes W)
  := do
  loop
    (fun (iter1, sum1) => check.ring.add_turns_loop.body polyWordInst turns
      «at» step «by» iter1 sum1)
    (iter, sum)

/-- [large_engine::check::ring::add_turns]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.add_turns
  {W : Type} (polyWordInst : poly.Word W) (sum : poly.eight.Lanes W)
  (turns : Slice (poly.eight.Lanes W)) (p : (Std.Usize × Std.Usize))
  («by» : Array (poly.eight.Lanes W) 8#usize) :
  Result (poly.eight.Lanes W)
  := do
  let («at», step) := p
  check.ring.add_turns_loop polyWordInst { start := 0#usize, «end» := 8#usize }
    sum turns «at» step «by»

/-- [large_engine::check::ring::point_product]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.point_product_loop.body
  {W : Type} (polyWordInst : poly.Word W) (x : Slice (poly.eight.Lanes W))
  (y : Slice (poly.eight.Lanes W)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : poly.eight.Lanes W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W))
    (poly.eight.Lanes W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i := Slice.len x
    let i1 ← c * i
    let i2 ← i1 + t
    let l ← Slice.index_usize y i2
    let l1 ← Slice.index_usize x t
    let t1 ← Array.index_usize l1 c
    let a := Array.repeat 8#usize t1
    let l2 ← poly.eight.Lanes.Insts.Large_enginePolyWord.mul polyWordInst l a
    let sum1 ←
      poly.eight.Lanes.Insts.Large_enginePolyWord.add polyWordInst sum l2
    ok (cont (iter1, sum1))

/-- [large_engine::check::ring::point_product]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.point_product_loop
  {W : Type} (polyWordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (poly.eight.Lanes W))
  (y : Slice (poly.eight.Lanes W)) (t : Std.Usize) (sum : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  loop
    (fun (iter1, sum1) => check.ring.point_product_loop.body polyWordInst x y t
      iter1 sum1)
    (iter, sum)

/-- [large_engine::check::ring::point_product]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.point_product
  {W : Type} (polyWordInst : poly.Word W) (x : Slice (poly.eight.Lanes W))
  (y : Slice (poly.eight.Lanes W)) (t : Std.Usize) :
  Result (poly.eight.Lanes W)
  := do
  let l ← Slice.index_usize y t
  let l1 ← Slice.index_usize x t
  let t1 ← Array.index_usize l1 0#usize
  let a := Array.repeat 8#usize t1
  let sum ← poly.eight.Lanes.Insts.Large_enginePolyWord.mul polyWordInst l a
  check.ring.point_product_loop polyWordInst
    { start := 1#usize, «end» := 8#usize } x y t sum

/-- [large_engine::check::ring::{impl core::ops::drop::Drop for large_engine::check::ring::Scratch<W>}::drop]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.Scratch.Insts.CoreOpsDropDrop.drop
  {W : Type} (polyWordInst : poly.Word W) (self : check.ring.Scratch W) :
  Result (check.ring.Scratch W)
  := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes polyWordInst)) self.left
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes polyWordInst)) self.right
  ok { self with left := a, right := a1 }

/-- Trait implementation: [large_engine::check::ring::{impl core::ops::drop::Drop for large_engine::check::ring::Scratch<W>}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.Scratch.Insts.CoreOpsDropDrop {W : Type} (polyWordInst :
  poly.Word W) : core.ops.drop.Drop (check.ring.Scratch W) := {
  drop := check.ring.Scratch.Insts.CoreOpsDropDrop.drop polyWordInst
}

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::NONE]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE
  : Array (poly.eight.Lanes Std.U32) 256#usize :=
  let a := Array.repeat 8#usize 0#u32
  Array.repeat 256#usize a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::run_at]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run_at
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U32)) (i : Std.Usize)
  (period : Std.Usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes
      Std.U32)))
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE
      { «end» := period }
  let i1 ← i + period
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      (poly.eight.Lanes Std.U32)) run1 { start := i, «end» := i1 }
  let s2 ←
    core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
      core.marker.CopyU32) s s1
  ok (index_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_run]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop0.body
  (point : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  («by» : Array (poly.eight.Lanes Std.U32) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U32) 8#usize)) (Array (poly.eight.Lanes Std.U32)
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «by»)
  | some c =>
    let i ← Array.index_usize point c
    let i1 ← lift (UScalar.cast .U32 i)
    let a := Array.repeat 8#usize i1
    let a1 ← Array.update «by» c a
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_run]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop0
  (iter : core.ops.range.Range Std.Usize) (point : Array Std.U64 8#usize)
  («by» : Array (poly.eight.Lanes Std.U32) 8#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 8#usize)
  := do
  loop
    (fun (iter1, by1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop0.body
      point iter1 by1)
    (iter, «by»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_run]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop1.body
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U32)) (i : Std.Usize)
  (period : Std.Usize) («by» : Array (poly.eight.Lanes Std.U32) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U32) 256#usize)) (Array (poly.eight.Lanes Std.U32)
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some t =>
    let l ← Array.index_usize «to» t
    let s := alloc.vec.Vec.deref run1
    let i1 ← i + t
    let i2 ← 2#usize * period
    let l1 ←
      check.ring.add_turns U32.Insts.Large_enginePolyWord l s (i1, i2) «by»
    let a ← Array.update «to» t l1
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_run]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop1
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize)
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U32)) (i : Std.Usize)
  (period : Std.Usize) («by» : Array (poly.eight.Lanes Std.U32) 8#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop1.body
      run1 i period «by» iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_run]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize)
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U32)) (i : Std.Usize)
  (period : Std.Usize) (point : Array Std.U64 8#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
  let «by» := Array.repeat 8#usize l
  let by1 ←
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop0
      { start := 0#usize, «end» := 8#usize } point «by»
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run_loop1
    { start := 0#usize, «end» := period } «to» run1 i period by1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::run]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run_loop.body
  (x : base.Planes base.Small Std.U32) («from» : Std.Usize)
  (period : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (poly.eight.Lanes Std.U32))) (alloc.vec.Vec (poly.eight.Lanes Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← base.Planes.plane base.Small.Insts.Large_engineBaseBaseU32 x c
    let i ← «from» + period
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s1 { start := «from», «end» := i }
    let s3 ← check.ring.lay_twice U32.Insts.Large_enginePolyWord s c s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::run]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run_loop
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes base.Small Std.U32)
  («from» : Std.Usize) (period : Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run_loop.body
      x «from» period iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::run]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run
  (x : base.Planes base.Small Std.U32) («from» : Std.Usize)
  (period : Std.Usize) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  := do
  let i ← 16#usize * period
  let out := alloc.vec.Vec.with_capacity (poly.eight.Lanes Std.U32) i
  let i1 ← 2#usize * period
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
  let out1 ←
    alloc.vec.Vec.resize (poly.eight.Lanes.Insts.CoreCloneClone
      core.clone.CloneU32) out i1 l
  let out2 ←
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run_loop
      { start := 0#usize, «end» := 8#usize } x «from» period out1
  check.ring.turned U32.Insts.Large_enginePolyWord out2

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_group]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_group_loop.body
  (a : Array Std.U32 256#usize) (x : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (poly.eight.Lanes Std.U32) 512#usize))) (alloc.vec.Vec (Array
    (poly.eight.Lanes Std.U32) 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some t =>
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (poly.eight.Lanes Std.U32) 512#usize)) «to» 0#usize
    let i ← t + 256#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice (poly.eight.Lanes
        Std.U32))) a1 { start := t, «end» := i }
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (poly.eight.Lanes Std.U32)) x t
    let s1 ← check.ring.add_point U32.Insts.Large_enginePolyWord s a l
    let a2 := index_mut_back1 s1
    let to1 := index_mut_back a2
    ok (cont (iter1, to1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_group]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_group_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize))
  (a : Array Std.U32 256#usize) (x : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  :
  Result (alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize))
  := do
  loop
    (fun (iter1, to1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_group_loop.body
      a x iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_group
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize))
  (a : Array Std.U32 256#usize) (x : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (room : check.ring.Scratch Std.U32) :
  Result ((alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize)) ×
    (check.ring.Scratch Std.U32))
  := do
  let i := alloc.vec.Vec.len x
  if i <= check.ring.SPARSE
  then
    let i1 := alloc.vec.Vec.len x
    let to1 ←
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_group_loop
        { start := 0#usize, «end» := i1 } «to» a x
    ok (to1, room)
  else
    let a1 ← check.ring.copies U32.Insts.Large_enginePolyWord room.left a
    let i1 := alloc.vec.Vec.len x
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes
        Std.U32))) room.right { «end» := i1 }
    let s1 := alloc.vec.Vec.deref x
    let s2 ←
      core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
        core.marker.CopyU32) s s1
    let a2 := index_mut_back s2
    let i2 := alloc.vec.Vec.len x
    let (s3, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes
        Std.U32))) a2 { start := i2 }
    let l ←
      poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
    let s4 ←
      core.slice.Slice.fill (poly.eight.Lanes.Insts.CoreCloneClone
        core.clone.CloneU32) s3 l
    let (a3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (poly.eight.Lanes Std.U32) 512#usize)) «to» 0#usize
    let a4 := index_mut_back1 s4
    let (r, a5) ←
      poly.eight.Room.add U32.Insts.Large_enginePolyWord room.room a3 a1 a4
    let to1 := index_mut_back2 a5
    ok (to1, { room := r, left := a1, right := a4 })

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::product]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.product_loop.body
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (y : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (poly.eight.Lanes Std.U32))) (alloc.vec.Vec (poly.eight.Lanes Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let s := alloc.vec.Vec.deref x
    let s1 := alloc.vec.Vec.deref y
    let l ← check.ring.point_product U32.Insts.Large_enginePolyWord s s1 t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (poly.eight.Lanes Std.U32)) out t
    let out1 := index_mut_back l
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::product]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.product_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (y : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.product_loop.body
      x y iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::product]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.product
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (y : alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  := do
  let i := alloc.vec.Vec.len x
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.product_loop
    { start := 0#usize, «end» := i } x y out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::turns]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.turns
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  := do
  let i := alloc.vec.Vec.len x
  let i1 ← 8#usize * i
  let out := alloc.vec.Vec.with_capacity (poly.eight.Lanes Std.U32) i1
  let s := alloc.vec.Vec.deref x
  let out1 ←
    alloc.vec.Vec.extend_from_slice (poly.eight.Lanes.Insts.CoreCloneClone
      core.clone.CloneU32) out s
  check.ring.turned U32.Insts.Large_enginePolyWord out1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::point]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.point_loop.body
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (poly.eight.Lanes Std.U32)) x t
    let i ← Array.index_usize l c
    let i1 ← lift (UScalar.cast .U64 i)
    let a ← Array.update out c i1
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::point]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.point_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32)) (t : Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.point_loop.body
      x t iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::point]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.point
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32)) (t : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.point_loop
    { start := 0#usize, «end» := 8#usize } x t out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::whole]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.whole
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  let i := alloc.vec.Vec.len x
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes
      Std.U32)))
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE
      { «end» := i }
  let s1 := alloc.vec.Vec.deref x
  let s2 ←
    core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
      core.marker.CopyU32) s s1
  ok (index_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::group]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.group_loop.body
  (x : base.Planes base.Small Std.U32) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (poly.eight.Lanes Std.U32))) (alloc.vec.Vec (poly.eight.Lanes Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← base.Planes.plane base.Small.Insts.Large_engineBaseBaseU32 x c
    let i ← «from» + count
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s1 { start := «from», «end» := i }
    let s3 ← check.ring.lay U32.Insts.Large_enginePolyWord s c s2 first step
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::group]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.group_loop
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes base.Small Std.U32)
  («from» : Std.Usize) (count : Std.Usize) (first : Std.Usize)
  (step : Std.Usize) (out : alloc.vec.Vec (poly.eight.Lanes Std.U32)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.group_loop.body
      x «from» count first step iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.group
  (x : base.Planes base.Small Std.U32) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize) (width : Std.Usize) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
  let out ←
    alloc.vec.from_elem (poly.eight.Lanes.Insts.CoreCloneClone
      core.clone.CloneU32) l width
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.group_loop
    { start := 0#usize, «end» := 8#usize } x «from» count first step out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_outer]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_outer
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize)
  (a : Array Std.U32 256#usize) (point : Array Std.U64 8#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut «to»)
  let l ← check.ring.lanes U32.Insts.Large_enginePolyWord point
  let s1 ← check.ring.add_point U32.Insts.Large_enginePolyWord s a l
  ok (to_slice_mut_back s1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::total]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.total
  («from» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize)) :
  Result ((Array Std.U32 256#usize) × (alloc.vec.Vec (Array (poly.eight.Lanes
    Std.U32) 512#usize)))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U32) 512#usize)) «from» 0#usize
  let out ← poly.eight.total U32.Insts.Large_enginePolyWord a
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U32) 512#usize)) «from» 0#usize
  let (s, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (poly.eight.Lanes Std.U32)))
      a1 ()
  let s1 ←
    Slice.Insts.ZeroizeZeroize.zeroize
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
      U32.Insts.Large_enginePolyWord) s
  let a2 := index_mut_back1 s1
  let from1 := index_mut_back a2
  ok (out, from1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::take]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.take
  («from» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize)) :
  Result ((Array (poly.eight.Lanes Std.U32) 256#usize) × (alloc.vec.Vec (Array
    (poly.eight.Lanes Std.U32) 512#usize)))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U32) 512#usize)) «from» 0#usize
  let out ←
    poly.reduce (poly.eight.Lanes.Insts.Large_enginePolyWord
      U32.Insts.Large_enginePolyWord) a
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U32) 512#usize)) «from» 0#usize
  let (s, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (poly.eight.Lanes Std.U32)))
      a1 ()
  let s1 ←
    Slice.Insts.ZeroizeZeroize.zeroize
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
      U32.Insts.Large_enginePolyWord) s
  let a2 := index_mut_back1 s1
  let from1 := index_mut_back a2
  ok (out, from1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_scaled_by]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_scaled_by
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize))
  (a : Array Std.U32 256#usize)
  (b : Array (poly.eight.Lanes Std.U32) 256#usize)
  (room : check.ring.Scratch Std.U32) :
  Result ((alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize)) ×
    (check.ring.Scratch Std.U32))
  := do
  let a1 ← check.ring.copies U32.Insts.Large_enginePolyWord room.left a
  let (a2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U32) 512#usize)) «to» 0#usize
  let (r, a3) ←
    poly.eight.Room.add U32.Insts.Large_enginePolyWord room.room a2 a1 b
  let to1 := index_mut_back a3
  ok (to1, { room with room := r, left := a1 })

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_lanewise]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_lanewise
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize))
  (a : Array (poly.eight.Lanes Std.U32) 256#usize)
  (b : Array (poly.eight.Lanes Std.U32) 256#usize)
  (room : check.ring.Scratch Std.U32) :
  Result ((alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize)) ×
    (check.ring.Scratch Std.U32))
  := do
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U32) 512#usize)) «to» 0#usize
  let (r, a2) ←
    poly.eight.Room.add U32.Insts.Large_enginePolyWord room.room a1 a b
  let to1 := index_mut_back a2
  ok (to1, { room with room := r })

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::sum]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.sum
  : Result (alloc.vec.Vec (Array (poly.eight.Lanes Std.U32) 512#usize)) := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
  let a := Array.repeat 512#usize l
  alloc.vec.from_elem (core.clone.CloneArray 512#usize
    (poly.eight.Lanes.Insts.CoreCloneClone core.clone.CloneU32)) a 1#usize

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::shift]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.shift
  (a : Array (poly.eight.Lanes Std.U32) 256#usize) (t : Std.Usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
  let wide := Array.repeat 512#usize l
  let i ← t + 256#usize
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice (poly.eight.Lanes Std.U32)))
      wide { start := t, «end» := i }
  let s1 ← lift (Array.to_slice a)
  let s2 ←
    core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
      core.marker.CopyU32) s s1
  let wide1 := index_mut_back s2
  poly.reduce (poly.eight.Lanes.Insts.Large_enginePolyWord
    U32.Insts.Large_enginePolyWord) wide1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_to]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_to_loop.body
  (a : Array (poly.eight.Lanes Std.U32) 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U32) 256#usize)) (Array (poly.eight.Lanes Std.U32)
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let l ← Array.index_usize «to» i
    let l1 ← Array.index_usize a i
    let l2 ←
      poly.eight.Lanes.Insts.Large_enginePolyWord.add
        U32.Insts.Large_enginePolyWord l l1
    let a1 ← Array.update «to» i l2
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_to]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_to_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize)
  (a : Array (poly.eight.Lanes Std.U32) 256#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_to_loop.body
      a iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_to]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_to
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize)
  (a : Array (poly.eight.Lanes Std.U32) 256#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_to_loop
    { start := 0#usize, «end» := 256#usize } «to» a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::set_lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.set_lane
  («to» : Array (poly.eight.Lanes Std.U32) 256#usize) (c : Std.Usize)
  (a : Array Std.U32 256#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  poly.eight.put U32.Insts.Large_enginePolyWord «to» c a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.lane
  (a : Array (poly.eight.Lanes Std.U32) 256#usize) (c : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  poly.eight.take U32.Insts.Large_enginePolyWord a c

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::powers]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.powers_loop.body
  (each : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (poly.eight.Lanes Std.U32) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U32) 256#usize)) (Array (poly.eight.Lanes Std.U32)
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) each c
    let out1 ← poly.eight.put U32.Insts.Large_enginePolyWord out c a
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::powers]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.powers_loop
  (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec (Array Std.U32 256#usize))
  (out : Array (poly.eight.Lanes Std.U32) 256#usize) :
  Result (Array (poly.eight.Lanes Std.U32) 256#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.powers_loop.body
      each iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::powers]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.powers
  : Result (Array (poly.eight.Lanes Std.U32) 256#usize) := do
  let s ← seed_engine.small.Small.of 16#usize
  let each ← poly.powers U32.Insts.Large_enginePolyWord s 32#usize
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.powers_loop
    { start := 0#usize, «end» := 8#usize } each
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::write]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.write
  (plane : Slice Std.U32) («at» : Std.Usize) (a : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  let s ← lift (Array.to_slice a)
  base.Small.Insts.Large_engineBaseBaseU32.add_lanes plane «at» s 0#usize
    256#usize

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::ZERO]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.ZERO
  : Array Std.U32 256#usize :=
  Array.repeat 256#usize 0#u32

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::read]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.read
  (plane : Slice Std.U32) («at» : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let (s, to_slice_mut_back) ←
    lift (Array.to_slice_mut
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.ZERO)
  let i ← «at» + 256#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) plane { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  ok (to_slice_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::is_node]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.is_node
  (a : Array Std.U32 256#usize) : Result Bool := do
  let k ← poly.low U32.Insts.Large_enginePolyWord a
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.is_node
    k

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::node]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.node_loop.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 m)
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u32)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::node]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.node_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.node_loop.body
      m iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::node]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.node
  (m : Std.Usize) : Result (Array Std.U32 256#usize) := do
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.node_loop
    { start := 0#usize, «end» := 4#usize } m
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.ZERO

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::draw_one]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.draw_one
  (s : mldsa.keccak.Stream) :
  Result ((Array Std.U32 256#usize) × mldsa.keccak.Stream)
  := do
  let (s1, to_slice_mut_back) ←
    lift (Array.to_slice_mut
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.ZERO)
  let i ← base.Ring.bits base.Small.Insts.Large_engineBaseBaseU32.RING
  let (s2, s3) ← base.Small.Insts.Large_engineBaseBaseU32.draw s s1 256#usize i
  let out := to_slice_mut_back s3
  ok (out, s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::invert]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.invert
  (a : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  poly.inverse U32.Insts.Large_enginePolyWord a 32#usize

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::add_value]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_value
  («to» : Array Std.U32 256#usize) (a : Array Std.U32 256#usize) (s : Std.U64)
  :
  Result (Array Std.U32 256#usize)
  := do
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut «to»)
  let i ← lift (UScalar.cast .U32 s)
  let s2 ← poly.add_scaled U32.Insts.Large_enginePolyWord s1 a i
  ok (to_slice_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::times]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.times
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  poly.times U32.Insts.Large_enginePolyWord a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::plus]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.plus
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  poly.plus U32.Insts.Large_enginePolyWord a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}::room]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.room
  : Result (check.ring.Scratch Std.U32) := do
  let r ← poly.eight.Room.new U32.Insts.Large_enginePolyWord
  ok
    {
      room := r,
      left :=
        base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE,
      right :=
        base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE
    }

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Check<[u32; 256usize], [large_engine::poly::eight::Lanes<u32>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u32>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u32>>, large_engine::check::ring::Scratch<u32>, u32> for large_engine::base::Small}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
  : check.ring.Check base.Small (Array Std.U32 256#usize) (Array
  (poly.eight.Lanes Std.U32) 256#usize) (alloc.vec.Vec (Array (poly.eight.Lanes
  Std.U32) 512#usize)) (alloc.vec.Vec (poly.eight.Lanes Std.U32))
  (alloc.vec.Vec (poly.eight.Lanes Std.U32)) (check.ring.Scratch Std.U32)
  Std.U32 := {
  ZERO := ok
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.ZERO
  NONE := ok
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE
  baseHeldInst := base.Small.Insts.Large_engineBaseHeldU32
  SingleInst := check.ring.Single.Blanket (Array.Insts.CoreMarkerCopy 256#usize
    core.marker.CopyU32) (Array.Insts.ZeroizeZeroize 256#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
  TensorInst := check.ring.Tensor.Blanket (Array.Insts.CoreMarkerCopy 256#usize
    (poly.eight.Lanes.Insts.CoreMarkerCopy core.marker.CopyU32))
    (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
    (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U32.Insts.Large_enginePolyWord)))
  SummedInst := check.ring.Summed.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (Array.Insts.ZeroizeZeroize 512#usize (zeroize.Zeroize.Blanket
    (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U32.Insts.Large_enginePolyWord))))
  GroupedInst := check.ring.Grouped.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U32.Insts.Large_enginePolyWord)))
  TurnedInst := check.ring.Turned.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U32.Insts.Large_enginePolyWord)))
  room :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.room
  plus :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.plus
  times :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.times
  add_value :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_value
  invert :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.invert
  draw_one :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.draw_one
  node :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.node
  is_node :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.is_node
  read :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.read
  write :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.write
  powers :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.powers
  lane :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.lane
  set_lane :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.set_lane
  add_to :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_to
  shift :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.shift
  sum :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.sum
  add_lanewise :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_lanewise
  add_scaled_by :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_scaled_by
  take :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.take
  total :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.total
  add_outer :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_outer
  group :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.group
  whole :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.whole
  point :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.point
  turns :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.turns
  product :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.product
  add_group :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_group
  run :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run
  add_run :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.add_run
  run_at :=
    base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.run_at
}

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::NONE]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE
  : Array (poly.eight.Lanes Std.U64) 256#usize :=
  let a := Array.repeat 8#usize 0#u64
  Array.repeat 256#usize a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::run_at]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run_at
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U64)) (i : Std.Usize)
  (period : Std.Usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes
      Std.U64)))
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE
      { «end» := period }
  let i1 ← i + period
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      (poly.eight.Lanes Std.U64)) run1 { start := i, «end» := i1 }
  let s2 ←
    core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
      core.marker.CopyU64) s s1
  ok (index_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_run]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop0.body
  (point : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  («by» : Array (poly.eight.Lanes Std.U64) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U64) 8#usize)) (Array (poly.eight.Lanes Std.U64)
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «by»)
  | some c =>
    let i ← Array.index_usize point c
    let a := Array.repeat 8#usize i
    let a1 ← Array.update «by» c a
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_run]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop0
  (iter : core.ops.range.Range Std.Usize) (point : Array Std.U64 8#usize)
  («by» : Array (poly.eight.Lanes Std.U64) 8#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 8#usize)
  := do
  loop
    (fun (iter1, by1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop0.body
      point iter1 by1)
    (iter, «by»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_run]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop1.body
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U64)) (i : Std.Usize)
  (period : Std.Usize) («by» : Array (poly.eight.Lanes Std.U64) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U64) 256#usize)) (Array (poly.eight.Lanes Std.U64)
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some t =>
    let l ← Array.index_usize «to» t
    let s := alloc.vec.Vec.deref run1
    let i1 ← i + t
    let i2 ← 2#usize * period
    let l1 ←
      check.ring.add_turns U64.Insts.Large_enginePolyWord l s (i1, i2) «by»
    let a ← Array.update «to» t l1
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_run]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop1
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize)
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U64)) (i : Std.Usize)
  (period : Std.Usize) («by» : Array (poly.eight.Lanes Std.U64) 8#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop1.body
      run1 i period «by» iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_run]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize)
  (run1 : alloc.vec.Vec (poly.eight.Lanes Std.U64)) (i : Std.Usize)
  (period : Std.Usize) (point : Array Std.U64 8#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU64
  let «by» := Array.repeat 8#usize l
  let by1 ←
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop0
      { start := 0#usize, «end» := 8#usize } point «by»
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run_loop1
    { start := 0#usize, «end» := period } «to» run1 i period by1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::run]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run_loop.body
  (x : base.Planes base.Wide Std.U64) («from» : Std.Usize) (period : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (poly.eight.Lanes Std.U64))) (alloc.vec.Vec (poly.eight.Lanes Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← base.Planes.plane base.Wide.Insts.Large_engineBaseBaseU64 x c
    let i ← «from» + period
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s1 { start := «from», «end» := i }
    let s3 ← check.ring.lay_twice U64.Insts.Large_enginePolyWord s c s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::run]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run_loop
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes base.Wide Std.U64)
  («from» : Std.Usize) (period : Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run_loop.body
      x «from» period iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::run]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run
  (x : base.Planes base.Wide Std.U64) («from» : Std.Usize) (period : Std.Usize)
  :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  := do
  let i ← 16#usize * period
  let out := alloc.vec.Vec.with_capacity (poly.eight.Lanes Std.U64) i
  let i1 ← 2#usize * period
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU64
  let out1 ←
    alloc.vec.Vec.resize (poly.eight.Lanes.Insts.CoreCloneClone
      core.clone.CloneU64) out i1 l
  let out2 ←
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run_loop
      { start := 0#usize, «end» := 8#usize } x «from» period out1
  check.ring.turned U64.Insts.Large_enginePolyWord out2

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_group]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_group_loop.body
  (a : Array Std.U64 256#usize) (x : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (poly.eight.Lanes Std.U64) 512#usize))) (alloc.vec.Vec (Array
    (poly.eight.Lanes Std.U64) 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some t =>
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (poly.eight.Lanes Std.U64) 512#usize)) «to» 0#usize
    let i ← t + 256#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice (poly.eight.Lanes
        Std.U64))) a1 { start := t, «end» := i }
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (poly.eight.Lanes Std.U64)) x t
    let s1 ← check.ring.add_point U64.Insts.Large_enginePolyWord s a l
    let a2 := index_mut_back1 s1
    let to1 := index_mut_back a2
    ok (cont (iter1, to1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_group]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_group_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize))
  (a : Array Std.U64 256#usize) (x : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  :
  Result (alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize))
  := do
  loop
    (fun (iter1, to1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_group_loop.body
      a x iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_group
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize))
  (a : Array Std.U64 256#usize) (x : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (room : check.ring.Scratch Std.U64) :
  Result ((alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize)) ×
    (check.ring.Scratch Std.U64))
  := do
  let i := alloc.vec.Vec.len x
  if i <= check.ring.SPARSE
  then
    let i1 := alloc.vec.Vec.len x
    let to1 ←
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_group_loop
        { start := 0#usize, «end» := i1 } «to» a x
    ok (to1, room)
  else
    let a1 ← check.ring.copies U64.Insts.Large_enginePolyWord room.left a
    let i1 := alloc.vec.Vec.len x
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes
        Std.U64))) room.right { «end» := i1 }
    let s1 := alloc.vec.Vec.deref x
    let s2 ←
      core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
        core.marker.CopyU64) s s1
    let a2 := index_mut_back s2
    let i2 := alloc.vec.Vec.len x
    let (s3, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes
        Std.U64))) a2 { start := i2 }
    let l ←
      poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU64
    let s4 ←
      core.slice.Slice.fill (poly.eight.Lanes.Insts.CoreCloneClone
        core.clone.CloneU64) s3 l
    let (a3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (poly.eight.Lanes Std.U64) 512#usize)) «to» 0#usize
    let a4 := index_mut_back1 s4
    let (r, a5) ←
      poly.eight.Room.add U64.Insts.Large_enginePolyWord room.room a3 a1 a4
    let to1 := index_mut_back2 a5
    ok (to1, { room := r, left := a1, right := a4 })

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::product]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.product_loop.body
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (y : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (poly.eight.Lanes Std.U64))) (alloc.vec.Vec (poly.eight.Lanes Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let s := alloc.vec.Vec.deref x
    let s1 := alloc.vec.Vec.deref y
    let l ← check.ring.point_product U64.Insts.Large_enginePolyWord s s1 t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (poly.eight.Lanes Std.U64)) out t
    let out1 := index_mut_back l
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::product]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.product_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (y : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.product_loop.body
      x y iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::product]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.product
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (y : alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  := do
  let i := alloc.vec.Vec.len x
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.product_loop
    { start := 0#usize, «end» := i } x y out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::turns]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.turns
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  := do
  let i := alloc.vec.Vec.len x
  let i1 ← 8#usize * i
  let out := alloc.vec.Vec.with_capacity (poly.eight.Lanes Std.U64) i1
  let s := alloc.vec.Vec.deref x
  let out1 ←
    alloc.vec.Vec.extend_from_slice (poly.eight.Lanes.Insts.CoreCloneClone
      core.clone.CloneU64) out s
  check.ring.turned U64.Insts.Large_enginePolyWord out1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::point]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.point_loop.body
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (poly.eight.Lanes Std.U64)) x t
    let i ← Array.index_usize l c
    let a ← Array.update out c i
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::point]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.point_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64)) (t : Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.point_loop.body
      x t iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::point]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.point
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64)) (t : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.point_loop
    { start := 0#usize, «end» := 8#usize } x t out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::whole]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.whole
  (x : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  let i := alloc.vec.Vec.len x
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes
      Std.U64)))
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE
      { «end» := i }
  let s1 := alloc.vec.Vec.deref x
  let s2 ←
    core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
      core.marker.CopyU64) s s1
  ok (index_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::group]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.group_loop.body
  (x : base.Planes base.Wide Std.U64) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (poly.eight.Lanes Std.U64))) (alloc.vec.Vec (poly.eight.Lanes Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← base.Planes.plane base.Wide.Insts.Large_engineBaseBaseU64 x c
    let i ← «from» + count
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s1 { start := «from», «end» := i }
    let s3 ← check.ring.lay U64.Insts.Large_enginePolyWord s c s2 first step
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::group]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.group_loop
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes base.Wide Std.U64)
  («from» : Std.Usize) (count : Std.Usize) (first : Std.Usize)
  (step : Std.Usize) (out : alloc.vec.Vec (poly.eight.Lanes Std.U64)) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.group_loop.body
      x «from» count first step iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.group
  (x : base.Planes base.Wide Std.U64) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize) (width : Std.Usize) :
  Result (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU64
  let out ←
    alloc.vec.from_elem (poly.eight.Lanes.Insts.CoreCloneClone
      core.clone.CloneU64) l width
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.group_loop
    { start := 0#usize, «end» := 8#usize } x «from» count first step out

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_outer]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_outer
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize)
  (a : Array Std.U64 256#usize) (point : Array Std.U64 8#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut «to»)
  let l ← check.ring.lanes U64.Insts.Large_enginePolyWord point
  let s1 ← check.ring.add_point U64.Insts.Large_enginePolyWord s a l
  ok (to_slice_mut_back s1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::total]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.total
  («from» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize)) :
  Result ((Array Std.U64 256#usize) × (alloc.vec.Vec (Array (poly.eight.Lanes
    Std.U64) 512#usize)))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U64) 512#usize)) «from» 0#usize
  let out ← poly.eight.total U64.Insts.Large_enginePolyWord a
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U64) 512#usize)) «from» 0#usize
  let (s, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (poly.eight.Lanes Std.U64)))
      a1 ()
  let s1 ←
    Slice.Insts.ZeroizeZeroize.zeroize
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
      U64.Insts.Large_enginePolyWord) s
  let a2 := index_mut_back1 s1
  let from1 := index_mut_back a2
  ok (out, from1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::take]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.take
  («from» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize)) :
  Result ((Array (poly.eight.Lanes Std.U64) 256#usize) × (alloc.vec.Vec (Array
    (poly.eight.Lanes Std.U64) 512#usize)))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U64) 512#usize)) «from» 0#usize
  let out ←
    poly.reduce (poly.eight.Lanes.Insts.Large_enginePolyWord
      U64.Insts.Large_enginePolyWord) a
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U64) 512#usize)) «from» 0#usize
  let (s, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (poly.eight.Lanes Std.U64)))
      a1 ()
  let s1 ←
    Slice.Insts.ZeroizeZeroize.zeroize
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
      U64.Insts.Large_enginePolyWord) s
  let a2 := index_mut_back1 s1
  let from1 := index_mut_back a2
  ok (out, from1)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_scaled_by]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_scaled_by
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize))
  (a : Array Std.U64 256#usize)
  (b : Array (poly.eight.Lanes Std.U64) 256#usize)
  (room : check.ring.Scratch Std.U64) :
  Result ((alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize)) ×
    (check.ring.Scratch Std.U64))
  := do
  let a1 ← check.ring.copies U64.Insts.Large_enginePolyWord room.left a
  let (a2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U64) 512#usize)) «to» 0#usize
  let (r, a3) ←
    poly.eight.Room.add U64.Insts.Large_enginePolyWord room.room a2 a1 b
  let to1 := index_mut_back a3
  ok (to1, { room with room := r, left := a1 })

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_lanewise]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_lanewise
  («to» : alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize))
  (a : Array (poly.eight.Lanes Std.U64) 256#usize)
  (b : Array (poly.eight.Lanes Std.U64) 256#usize)
  (room : check.ring.Scratch Std.U64) :
  Result ((alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize)) ×
    (check.ring.Scratch Std.U64))
  := do
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (poly.eight.Lanes Std.U64) 512#usize)) «to» 0#usize
  let (r, a2) ←
    poly.eight.Room.add U64.Insts.Large_enginePolyWord room.room a1 a b
  let to1 := index_mut_back a2
  ok (to1, { room with room := r })

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::sum]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.sum
  : Result (alloc.vec.Vec (Array (poly.eight.Lanes Std.U64) 512#usize)) := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU64
  let a := Array.repeat 512#usize l
  alloc.vec.from_elem (core.clone.CloneArray 512#usize
    (poly.eight.Lanes.Insts.CoreCloneClone core.clone.CloneU64)) a 1#usize

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::shift]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.shift
  (a : Array (poly.eight.Lanes Std.U64) 256#usize) (t : Std.Usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU64
  let wide := Array.repeat 512#usize l
  let i ← t + 256#usize
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice (poly.eight.Lanes Std.U64)))
      wide { start := t, «end» := i }
  let s1 ← lift (Array.to_slice a)
  let s2 ←
    core.slice.Slice.copy_from_slice (poly.eight.Lanes.Insts.CoreMarkerCopy
      core.marker.CopyU64) s s1
  let wide1 := index_mut_back s2
  poly.reduce (poly.eight.Lanes.Insts.Large_enginePolyWord
    U64.Insts.Large_enginePolyWord) wide1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_to]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_to_loop.body
  (a : Array (poly.eight.Lanes Std.U64) 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U64) 256#usize)) (Array (poly.eight.Lanes Std.U64)
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let l ← Array.index_usize «to» i
    let l1 ← Array.index_usize a i
    let l2 ←
      poly.eight.Lanes.Insts.Large_enginePolyWord.add
        U64.Insts.Large_enginePolyWord l l1
    let a1 ← Array.update «to» i l2
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_to]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_to_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize)
  (a : Array (poly.eight.Lanes Std.U64) 256#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  loop
    (fun (iter1, to1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_to_loop.body
      a iter1 to1)
    (iter, «to»)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_to]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_to
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize)
  (a : Array (poly.eight.Lanes Std.U64) 256#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_to_loop
    { start := 0#usize, «end» := 256#usize } «to» a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::set_lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.set_lane
  («to» : Array (poly.eight.Lanes Std.U64) 256#usize) (c : Std.Usize)
  (a : Array Std.U64 256#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  poly.eight.put U64.Insts.Large_enginePolyWord «to» c a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.lane
  (a : Array (poly.eight.Lanes Std.U64) 256#usize) (c : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  poly.eight.take U64.Insts.Large_enginePolyWord a c

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::powers]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.powers_loop.body
  (each : alloc.vec.Vec (Array Std.U64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (poly.eight.Lanes Std.U64) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes Std.U64) 256#usize)) (Array (poly.eight.Lanes Std.U64)
    256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        256#usize)) each c
    let out1 ← poly.eight.put U64.Insts.Large_enginePolyWord out c a
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::powers]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.powers_loop
  (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec (Array Std.U64 256#usize))
  (out : Array (poly.eight.Lanes Std.U64) 256#usize) :
  Result (Array (poly.eight.Lanes Std.U64) 256#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.powers_loop.body
      each iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::powers]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.powers
  : Result (Array (poly.eight.Lanes Std.U64) 256#usize) := do
  let s ← seed_engine.small.Small.of 16#usize
  let each ← poly.powers U64.Insts.Large_enginePolyWord s 64#usize
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.powers_loop
    { start := 0#usize, «end» := 8#usize } each
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::write]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.write
  (plane : Slice Std.U64) («at» : Std.Usize) (a : Array Std.U64 256#usize) :
  Result (Slice Std.U64)
  := do
  let s ← lift (Array.to_slice a)
  base.Wide.Insts.Large_engineBaseBaseU64.add_lanes plane «at» s 0#usize
    256#usize

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::ZERO]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.ZERO
  : Array Std.U64 256#usize :=
  Array.repeat 256#usize 0#u64

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::read]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.read
  (plane : Slice Std.U64) («at» : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  let (s, to_slice_mut_back) ←
    lift (Array.to_slice_mut
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.ZERO)
  let i ← «at» + 256#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) plane { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  ok (to_slice_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::is_node]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.is_node
  (a : Array Std.U64 256#usize) : Result Bool := do
  let k ← poly.low U64.Insts.Large_enginePolyWord a
  base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.is_node
    k

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::node]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.node_loop.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 m)
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::node]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.node_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (out : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.node_loop.body
      m iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::node]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.node
  (m : Std.Usize) : Result (Array Std.U64 256#usize) := do
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.node_loop
    { start := 0#usize, «end» := 4#usize } m
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.ZERO

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::draw_one]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.draw_one
  (s : mldsa.keccak.Stream) :
  Result ((Array Std.U64 256#usize) × mldsa.keccak.Stream)
  := do
  let (s1, to_slice_mut_back) ←
    lift (Array.to_slice_mut
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.ZERO)
  let i ← base.Ring.bits base.Wide.Insts.Large_engineBaseBaseU64.RING
  let (s2, s3) ← base.Wide.Insts.Large_engineBaseBaseU64.draw s s1 256#usize i
  let out := to_slice_mut_back s3
  ok (out, s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::invert]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.invert
  (a : Array Std.U64 256#usize) : Result (Array Std.U64 256#usize) := do
  poly.inverse U64.Insts.Large_enginePolyWord a 64#usize

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::add_value]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_value
  («to» : Array Std.U64 256#usize) (a : Array Std.U64 256#usize) (s : Std.U64)
  :
  Result (Array Std.U64 256#usize)
  := do
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut «to»)
  let s2 ← poly.add_scaled U64.Insts.Large_enginePolyWord s1 a s
  ok (to_slice_mut_back s2)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::times]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.times
  (a : Array Std.U64 256#usize) (b : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  poly.times U64.Insts.Large_enginePolyWord a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::plus]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.plus
  (a : Array Std.U64 256#usize) (b : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  poly.plus U64.Insts.Large_enginePolyWord a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}::room]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.room
  : Result (check.ring.Scratch Std.U64) := do
  let r ← poly.eight.Room.new U64.Insts.Large_enginePolyWord
  ok
    {
      room := r,
      left :=
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE,
      right :=
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE
    }

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Check<[u64; 256usize], [large_engine::poly::eight::Lanes<u64>; 256usize], alloc::vec::Vec<[large_engine::poly::eight::Lanes<u64>; 512usize]>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, alloc::vec::Vec<large_engine::poly::eight::Lanes<u64>>, large_engine::check::ring::Scratch<u64>, u64> for large_engine::base::Wide}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
  : check.ring.Check base.Wide (Array Std.U64 256#usize) (Array
  (poly.eight.Lanes Std.U64) 256#usize) (alloc.vec.Vec (Array (poly.eight.Lanes
  Std.U64) 512#usize)) (alloc.vec.Vec (poly.eight.Lanes Std.U64))
  (alloc.vec.Vec (poly.eight.Lanes Std.U64)) (check.ring.Scratch Std.U64)
  Std.U64 := {
  ZERO := ok
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.ZERO
  NONE := ok
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE
  baseHeldInst := base.Wide.Insts.Large_engineBaseHeldU64
  SingleInst := check.ring.Single.Blanket (Array.Insts.CoreMarkerCopy 256#usize
    core.marker.CopyU64) (Array.Insts.ZeroizeZeroize 256#usize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
  TensorInst := check.ring.Tensor.Blanket (Array.Insts.CoreMarkerCopy 256#usize
    (poly.eight.Lanes.Insts.CoreMarkerCopy core.marker.CopyU64))
    (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
    (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U64.Insts.Large_enginePolyWord)))
  SummedInst := check.ring.Summed.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (Array.Insts.ZeroizeZeroize 512#usize (zeroize.Zeroize.Blanket
    (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U64.Insts.Large_enginePolyWord))))
  GroupedInst := check.ring.Grouped.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U64.Insts.Large_enginePolyWord)))
  TurnedInst := check.ring.Turned.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    U64.Insts.Large_enginePolyWord)))
  room :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.room
  plus :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.plus
  times :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.times
  add_value :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_value
  invert :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.invert
  draw_one :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.draw_one
  node :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.node
  is_node :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.is_node
  read :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.read
  write :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.write
  powers :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.powers
  lane :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.lane
  set_lane :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.set_lane
  add_to :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_to
  shift :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.shift
  sum :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.sum
  add_lanewise :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_lanewise
  add_scaled_by :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_scaled_by
  take :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.take
  total :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.total
  add_outer :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_outer
  group :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.group
  whole :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.whole
  point :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.point
  turns :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.turns
  product :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.product
  add_group :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_group
  run :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run
  add_run :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.add_run
  run_at :=
    base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.run_at
}

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::run_at]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.run_at
  (f : seed_engine.fq.F) (i : Std.Usize) (i1 : Std.Usize) :
  Result seed_engine.fq.F
  := do
  ok seed_engine.fq.F.ZERO

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::add_run]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_run
  (f : seed_engine.fq.F) (f1 : seed_engine.fq.F) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U64 8#usize) :
  Result seed_engine.fq.F
  := do
  ok f

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::run]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.run
  (p : base.Planes base.Q Std.U32) (i : Std.Usize) (i1 : Std.Usize) :
  Result seed_engine.fq.F
  := do
  ok seed_engine.fq.F.ZERO

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::add_group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_group
  («to» : seed_engine.fq.F) (a : seed_engine.fq.F) (x : seed_engine.fq.F)
  (_ : Unit) :
  Result (seed_engine.fq.F × Unit)
  := do
  let f ← seed_engine.fq.F.times a x
  let to1 ← seed_engine.fq.F.plus «to» f
  ok (to1, ())

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::product]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.product_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F)
  (y : seed_engine.fq.F) (all : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.fq.F ×
    seed_engine.fq.F × (Array Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some t =>
    let i ← Array.index_usize x t
    let i1 ← Array.index_usize y t
    let i2 ← mldsa.ring.mul i i1
    let a ← Array.update all t i2
    ok (cont (iter1, x, y, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::product]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.product_loop
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F)
  (y : seed_engine.fq.F) (all : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, x1, y1, all1) =>
      base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.product_loop.body
      iter1 x1 y1 all1)
    (iter, x, y, all)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::product]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.product
  (x : seed_engine.fq.F) (y : seed_engine.fq.F) (out : seed_engine.fq.F) :
  Result seed_engine.fq.F
  := do
  let all := Array.repeat 11#usize 0#u32
  let all1 ←
    base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.product_loop
      { start := 0#usize, «end» := seed_engine.fq.DEGREE } x y all
  ok all1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::turns]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.turns
  (x : seed_engine.fq.F) : Result seed_engine.fq.F := do
  ok x

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::point]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.point
  (x : seed_engine.fq.F) (t : Std.Usize) : Result (Array Std.U64 8#usize) := do
  let i ← Array.index_usize x t
  let i1 ← lift (UScalar.cast .U64 i)
  points.constant i1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::whole]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.whole
  (x : seed_engine.fq.F) : Result seed_engine.fq.F := do
  ok x

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::group]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.group_loop.body
  (x : base.Planes base.Q Std.U32) («from» : Std.Usize) (first : Std.Usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «from» + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        x.data i1
    let i3 ← step * i
    let i4 ← first + i3
    let a ← Array.update out i4 i2
    ok (cont (iter1, a))

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::group]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.group_loop
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes base.Q Std.U32)
  («from» : Std.Usize) (first : Std.Usize) (step : Std.Usize)
  (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, out1) =>
      base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.group_loop.body x
      «from» first step iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::group]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.group
  (x : base.Planes base.Q Std.U32) («from» : Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (step : Std.Usize) (i : Std.Usize) :
  Result seed_engine.fq.F
  := do
  let out := Array.repeat 11#usize 0#u32
  let out1 ←
    base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.group_loop
      { start := 0#usize, «end» := count } x «from» first step out
  ok out1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::add_outer]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_outer
  («to» : seed_engine.fq.F) (a : seed_engine.fq.F)
  (point : Array Std.U64 8#usize) :
  Result seed_engine.fq.F
  := do
  let i ← Array.index_usize point 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let f ← seed_engine.fq.F.scale a i1
  seed_engine.fq.F.plus «to» f

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::total]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.total
  («from» : seed_engine.fq.F) :
  Result (seed_engine.fq.F × seed_engine.fq.F)
  := do
  core.mem.take seed_engine.fq.F.Insts.CoreDefaultDefault «from»

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::take]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.take
  («from» : seed_engine.fq.F) :
  Result (seed_engine.fq.F × seed_engine.fq.F)
  := do
  core.mem.take seed_engine.fq.F.Insts.CoreDefaultDefault «from»

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::add_scaled_by]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_scaled_by
  («to» : seed_engine.fq.F) (a : seed_engine.fq.F) (b : seed_engine.fq.F)
  (_ : Unit) :
  Result (seed_engine.fq.F × Unit)
  := do
  let f ← seed_engine.fq.F.times a b
  let to1 ← seed_engine.fq.F.plus «to» f
  ok (to1, ())

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::add_lanewise]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_lanewise
  («to» : seed_engine.fq.F) (a : seed_engine.fq.F) (b : seed_engine.fq.F)
  (_ : Unit) :
  Result (seed_engine.fq.F × Unit)
  := do
  let f ← seed_engine.fq.F.times a b
  let to1 ← seed_engine.fq.F.plus «to» f
  ok (to1, ())

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::sum]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.sum
  : Result seed_engine.fq.F := do
  ok seed_engine.fq.F.ZERO

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::shift]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.shift
  (a : seed_engine.fq.F) (t : Std.Usize) : Result seed_engine.fq.F := do
  let a1 := seed_engine.fq.F.ZERO
  let a2 ← Array.update a1 t 1#u32
  seed_engine.fq.F.times a a2

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::add_to]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_to
  («to» : seed_engine.fq.F) (a : seed_engine.fq.F) :
  Result seed_engine.fq.F
  := do
  seed_engine.fq.F.plus «to» a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::set_lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.set_lane
  («to» : seed_engine.fq.F) (i : Std.Usize) (a : seed_engine.fq.F) :
  Result seed_engine.fq.F
  := do
  ok a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::lane]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.lane
  (a : seed_engine.fq.F) (i : Std.Usize) : Result seed_engine.fq.F := do
  ok a

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::powers]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.powers
  : Result seed_engine.fq.F := do
  seed_engine.fq.F.embed 1#u32

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::write]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.write
  (plane : Slice Std.U32) («at» : Std.Usize) (a : seed_engine.fq.F) :
  Result (Slice Std.U32)
  := do
  let s ← lift (Array.to_slice a)
  base.Q.Insts.Large_engineBaseBaseU32.add_lanes plane «at» s 0#usize
    seed_engine.fq.DEGREE

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::read]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.read
  (plane : Slice Std.U32) («at» : Std.Usize) : Result seed_engine.fq.F := do
  let a := seed_engine.fq.F.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let i ← «at» + seed_engine.fq.DEGREE
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) plane { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  let a1 := to_slice_mut_back s2
  ok a1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::is_node]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.is_node
  (a : seed_engine.fq.F) : Result Bool := do
  let i ← Array.index_usize a 0#usize
  if i < 16#u32
  then
    let i1 ← Array.index_usize a 0#usize
    let f ← seed_engine.fq.F.embed i1
    seed_engine.fq.F.Insts.CoreCmpPartialEqF.eq a f
  else ok false

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::node]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.node
  (m : Std.Usize) : Result seed_engine.fq.F := do
  let i ← lift (UScalar.cast .U32 m)
  seed_engine.fq.F.embed i

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::draw_one]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.draw_one
  (s : mldsa.keccak.Stream) :
  Result (seed_engine.fq.F × mldsa.keccak.Stream)
  := do
  seed_engine.fq.F.draw s

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::invert]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.invert
  (a : seed_engine.fq.F) : Result seed_engine.fq.F := do
  let i ← Array.index_usize a 0#usize
  let i1 ← seed_engine.fq.inverse i
  seed_engine.fq.F.embed i1

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::add_value]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_value
  («to» : seed_engine.fq.F) (a : seed_engine.fq.F) (s : Std.U64) :
  Result seed_engine.fq.F
  := do
  let i ← lift (UScalar.cast .U32 s)
  let f ← seed_engine.fq.F.scale a i
  seed_engine.fq.F.plus «to» f

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::times]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.times
  (a : seed_engine.fq.F) (b : seed_engine.fq.F) : Result seed_engine.fq.F := do
  seed_engine.fq.F.times a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::plus]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.plus
  (a : seed_engine.fq.F) (b : seed_engine.fq.F) : Result seed_engine.fq.F := do
  seed_engine.fq.F.plus a b

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::room]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.room
  : Result Unit := do
  ok ()

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::NONE]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.NONE
  : seed_engine.fq.F :=
  seed_engine.fq.F.ZERO

/-- [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}::ZERO]
    Source: 'large-engine/src/check/ring.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.ZERO
  : seed_engine.fq.F :=
  seed_engine.fq.F.ZERO

/-- Trait implementation: [large_engine::check::ring::{impl large_engine::check::ring::Check<seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, seed_engine::fq::F, (), u32> for large_engine::base::Q}]
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32 : check.ring.Check
  base.Q seed_engine.fq.F seed_engine.fq.F seed_engine.fq.F seed_engine.fq.F
  seed_engine.fq.F Unit Std.U32 := {
  ZERO := ok base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.ZERO
  NONE := ok base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.NONE
  baseHeldInst := base.Q.Insts.Large_engineBaseHeldU32
  SingleInst := check.ring.Single.Blanket seed_engine.fq.F.Insts.CoreMarkerCopy
    (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)
  TensorInst := check.ring.Tensor.Blanket seed_engine.fq.F.Insts.CoreMarkerCopy
    (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)
  SummedInst := check.ring.Summed.Blanket (zeroize.Zeroize.Blanket
    seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)
  GroupedInst := check.ring.Grouped.Blanket (zeroize.Zeroize.Blanket
    seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)
  TurnedInst := check.ring.Turned.Blanket (zeroize.Zeroize.Blanket
    seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)
  room := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.room
  plus := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.plus
  times := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.times
  add_value := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_value
  invert := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.invert
  draw_one := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.draw_one
  node := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.node
  is_node := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.is_node
  read := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.read
  write := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.write
  powers := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.powers
  lane := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.lane
  set_lane := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.set_lane
  add_to := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_to
  shift := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.shift
  sum := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.sum
  add_lanewise :=
    base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_lanewise
  add_scaled_by :=
    base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_scaled_by
  take := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.take
  total := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.total
  add_outer := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_outer
  group := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.group
  whole := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.whole
  point := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.point
  turns := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.turns
  product := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.product
  add_group := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_group
  run := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.run
  add_run := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.add_run
  run_at := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.run_at
}

/-- [large_engine::check::ring::minus]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.minus
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Clause0_L) (b : Clause0_L) :
  Result Clause0_L
  := do
  let i ← CheckInst.baseHeldInst.BaseInst.neg 1#u64
  CheckInst.add_value a b i

/-- [large_engine::check::ring::embed]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.embed_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (z : Clause0_T) (a : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_L) Clause0_L)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let t ← CheckInst.lane z c
    let i ← Array.index_usize a c
    let out1 ← CheckInst.add_value out t i
    ok (cont (iter1, out1))

/-- [large_engine::check::ring::embed]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.embed_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (z : Clause0_T) (a : Array Std.U64 8#usize) (out : Clause0_L) :
  Result Clause0_L
  := do
  loop
    (fun (iter1, out1) => check.ring.embed_loop.body CheckInst z a iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::embed]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.embed
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (z : Clause0_T) (a : Array Std.U64 8#usize) :
  Result Clause0_L
  := do
  let out ← CheckInst.ZERO
  let r ← CheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes r
  check.ring.embed_loop CheckInst { start := 0#usize, «end» := i } z a out

/-- [large_engine::check::ring::scale]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.scale_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Clause0_T)
  (iter : core.ops.range.Range Std.Usize) (out : Clause0_T)
  (column : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T × (Array
    Std.U64 8#usize)) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let t ← CheckInst.lane a c
    let out1 ← CheckInst.add_outer out t column
    let column1 ← points.double CheckInst.baseHeldInst.BaseInst column
    ok (cont (iter1, out1, column1))

/-- [large_engine::check::ring::scale]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.scale_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (a : Clause0_T) (out : Clause0_T) (column : Array Std.U64 8#usize) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1, column1) => check.ring.scale_loop.body CheckInst a iter1
      out1 column1)
    (iter, out, column)

/-- [large_engine::check::ring::scale]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.scale
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Clause0_T) («by» : Array Std.U64 8#usize)
  :
  Result Clause0_T
  := do
  let out ← CheckInst.NONE
  let r ← CheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes r
  check.ring.scale_loop CheckInst { start := 0#usize, «end» := i } a out «by»

/-- [large_engine::check::ring::join]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.join
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (z : Clause0_T) (a : Clause0_T)
  (room : Clause0_Room) :
  Result (Clause0_L × Clause0_Room)
  := do
  let sum ← CheckInst.sum
  let (sum1, room1) ← CheckInst.add_lanewise sum z a room
  let (t, _) ← CheckInst.total sum1
  ok (t, room1)

/-- [large_engine::check::ring::add_times]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.add_times_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («at» : Std.Usize) (x : Std.U64) (point : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (all : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some d =>
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst all d
    let i ← Array.index_usize point d
    let i1 ← baseBaseInst.mul x i
    let s1 ← baseBaseInst.put s «at» i1
    let all1 := plane_mut_back s1
    ok (cont (iter1, all1))

/-- [large_engine::check::ring::add_times]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.add_times_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (all : base.Planes B Clause0_Word)
  («at» : Std.Usize) (x : Std.U64) (point : Array Std.U64 8#usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, all1) => check.ring.add_times_loop.body baseBaseInst «at» x
      point iter1 all1)
    (iter, all)

/-- [large_engine::check::ring::add_times]:
    Source: 'large-engine/src/check/ring.rs' -/
@[reducible]
def _root_.large_engine.check.ring.add_times
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (all : base.Planes B Clause0_Word) («at» : Std.Usize) (x : Std.U64)
  (point : Array Std.U64 8#usize) :
  Result (base.Planes B Clause0_Word)
  := do
  check.ring.add_times_loop baseBaseInst { start := 0#usize, «end» := 8#usize }
    all «at» x point

/-- [large_engine::check::ring::add_minimal]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.add_minimal_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (column : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some c =>
    let a ← Array.index_usize poly.MINIMAL i
    let i1 ← Array.index_usize a c
    let i2 ← baseBaseInst.of i1
    let a1 ← Array.update column c i2
    ok (cont (iter1, a1))

/-- [large_engine::check::ring::add_minimal]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.add_minimal_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (column : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, column1) => check.ring.add_minimal_loop0.body baseBaseInst i
      iter1 column1)
    (iter, column)

/-- [large_engine::check::ring::add_minimal]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.add_minimal_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (top : Std.Usize) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : base.Planes B Clause0_Word) (column : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × (Array Std.U64 8#usize)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let s ← base.Planes.plane baseBaseInst all c
    let x ← baseBaseInst.get s top
    let all1 ← check.ring.add_times baseBaseInst all «at» x column
    let column1 ← points.double baseBaseInst column
    ok (cont (iter1, all1, column1))

/-- [large_engine::check::ring::add_minimal]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.add_minimal_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (all : base.Planes B Clause0_Word)
  (top : Std.Usize) («at» : Std.Usize) (column : Array Std.U64 8#usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, all1, column1) => check.ring.add_minimal_loop1.body
      baseBaseInst top «at» iter1 all1 column1)
    (iter, all, column)

/-- [large_engine::check::ring::add_minimal]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.add_minimal
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (all : base.Planes B Clause0_Word) (top : Std.Usize) («at» : Std.Usize)
  (i : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  let column := Array.repeat 8#usize 0#u64
  let column1 ←
    check.ring.add_minimal_loop0 baseBaseInst
      { start := 0#usize, «end» := 8#usize } i column
  check.ring.add_minimal_loop1 baseBaseInst
    { start := 0#usize, «end» := 8#usize } all top «at» column1

/-- [large_engine::check::ring::lower]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.lower_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (low : Std.Usize) (top : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← top - low
    let i2 ← i1 + i
    let all1 ← check.ring.add_minimal baseBaseInst all top i2 i
    ok (cont (iter1, all1))

/-- [large_engine::check::ring::lower]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.lower_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (all : base.Planes B Clause0_Word)
  (low : Std.Usize) (top : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, all1) => check.ring.lower_loop0_loop0.body baseBaseInst low
      top iter1 all1)
    (iter, all)

/-- [large_engine::check::ring::lower]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.lower_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (low : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i ← n - 1#usize
    let top ← i - k
    let all1 ←
      check.ring.lower_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := low } all low top
    ok (cont (iter1, all1))

/-- [large_engine::check::ring::lower]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.lower_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (all : base.Planes B Clause0_Word)
  (low : Std.Usize) (n : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, all1) => check.ring.lower_loop0.body baseBaseInst low n iter1
      all1)
    (iter, all)

/-- [large_engine::check::ring::lower]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.lower
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (all : base.Planes B Clause0_Word) (low : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  let i ← all.count - low
  check.ring.lower_loop0 baseBaseInst { start := 0#usize, «end» := i } all low
    all.count

/-- [large_engine::check::ring::split]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.split
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Clause0_L) :
  Result (base.Planes B Clause0_Clause0_Clause0_Word)
  := do
  let r ← CheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let r1 ← CheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r1
  let all ← base.Planes.new CheckInst.baseHeldInst.BaseInst w n
  let low ← n / w
  let (s, plane_mut_back) ←
    base.Planes.plane_mut CheckInst.baseHeldInst.BaseInst all 0#usize
  let s1 ← CheckInst.write s 0#usize a
  let all1 := plane_mut_back s1
  let all2 ← check.ring.lower CheckInst.baseHeldInst.BaseInst all1 low
  base.Planes.part CheckInst.baseHeldInst.BaseInst all2 0#usize low

/-- [large_engine::check::ring::is_zero]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.is_zero_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (v : alloc.vec.Vec Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let i1 ← baseBaseInst.get s i
    let r ← baseBaseInst.RING
    let i2 ← base.Ring.bits r
    let i3 ← base.mask i2
    let i4 ← lift (i1 &&& i3)
    let any1 ← lift (any ||| i4)
    ok (cont (iter1, any1))

/-- [large_engine::check::ring::is_zero]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.is_zero_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.ring.is_zero_loop.body baseBaseInst v iter1
      any1)
    (iter, any)

/-- [large_engine::check::ring::is_zero]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.is_zero
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : base.Planes B Clause0_Word) :
  Result Bool
  := do
  let any ←
    check.ring.is_zero_loop baseBaseInst { start := 0#usize, «end» := x.count }
      x.data 0#u64
  ok (any = 0#u64)

/-- [large_engine::check::ring::vanishes]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.vanishes
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Clause0_L) :
  Result Bool
  := do
  let r ← CheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.degree r
  let plane ← base.Planes.new CheckInst.baseHeldInst.BaseInst 1#usize i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut plane.data)
  let s1 ← CheckInst.write s 0#usize a
  let v := deref_mut_back s1
  check.ring.is_zero CheckInst.baseHeldInst.BaseInst { plane with data := v }

/-- [large_engine::check::ring::basis]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.basis_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («at» : Clause0_L) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (after : alloc.vec.Vec Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L)) (alloc.vec.Vec Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done after)
  | some k =>
    let i ← n - k
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        after i
    let i1 ← n - 1#usize
    let i2 ← i1 - k
    let t1 ← CheckInst.node i2
    let t2 ← check.ring.minus CheckInst «at» t1
    let t3 ← CheckInst.times t t2
    let i3 ← n - 1#usize
    let i4 ← i3 - k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        after i4
    let after1 := index_mut_back t3
    ok (cont (iter1, after1))

/-- [large_engine::check::ring::basis]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.basis_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («at» : Clause0_L) (n : Std.Usize) (after : alloc.vec.Vec Clause0_L) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  loop
    (fun (iter1, after1) => check.ring.basis_loop0.body CheckInst «at» n iter1
      after1)
    (iter, after)

/-- [large_engine::check::ring::basis]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.basis_loop1.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (below : Slice Clause0_L) («at» : Clause0_L)
  (after : alloc.vec.Vec Clause0_L) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Clause0_L) (before : Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L) × Clause0_L) (alloc.vec.Vec Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize below i
    let i1 ← i + 1#usize
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        after i1
    let t2 ← CheckInst.times before t1
    let t3 ← CheckInst.times t t2
    let out1 ← alloc.vec.Vec.push out t3
    let t4 ← CheckInst.node i
    let t5 ← check.ring.minus CheckInst «at» t4
    let before1 ← CheckInst.times before t5
    ok (cont (iter1, out1, before1))

/-- [large_engine::check::ring::basis]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.basis_loop1
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (below : Slice Clause0_L) («at» : Clause0_L)
  (after : alloc.vec.Vec Clause0_L) (out : alloc.vec.Vec Clause0_L)
  (before : Clause0_L) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  loop
    (fun (iter1, out1, before1) => check.ring.basis_loop1.body CheckInst below
      «at» after iter1 out1 before1)
    (iter, out, before)

/-- [large_engine::check::ring::basis]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.basis
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (below : Slice Clause0_L) («at» : Clause0_L) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  let n := Slice.len below
  let t ← CheckInst.node 1#usize
  let i := Slice.len below
  let i1 ← i + 1#usize
  let after ←
    alloc.vec.from_elem CheckInst.SingleInst.coremarkerCopyInst.cloneInst t i1
  let after1 ←
    check.ring.basis_loop0 CheckInst { start := 0#usize, «end» := n } «at» n
      after
  let out := alloc.vec.Vec.with_capacity Clause0_L n
  let before ← CheckInst.node 1#usize
  check.ring.basis_loop1 CheckInst { start := 0#usize, «end» := n } below «at»
    after1 out before

/-- [large_engine::check::ring::denominators]: loop body 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.denominators_loop0_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L)) (alloc.vec.Vec Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    if m != i
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
          out i
      let t1 ← CheckInst.node i
      let t2 ← CheckInst.node m
      let t3 ← check.ring.minus CheckInst t1 t2
      let t4 ← CheckInst.times t t3
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Clause0_L) out i
      let out1 := index_mut_back t4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::check::ring::denominators]: loop 1:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.denominators_loop0_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Clause0_L) (i : Std.Usize) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  loop
    (fun (iter1, out1) => check.ring.denominators_loop0_loop0.body CheckInst i
      iter1 out1)
    (iter, out)

/-- [large_engine::check::ring::denominators]: loop body 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.denominators_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Clause0_L)
  (before : alloc.vec.Vec Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L) × (alloc.vec.Vec Clause0_L)) ((alloc.vec.Vec Clause0_L) ×
    (alloc.vec.Vec Clause0_L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, before))
  | some i =>
    let out1 ←
      check.ring.denominators_loop0_loop0 CheckInst
        { start := 0#usize, «end» := n } out i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        before i
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        out1 i
    let t2 ← CheckInst.times t t1
    let i1 ← i + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        before i1
    let before1 := index_mut_back t2
    ok (cont (iter1, out1, before1))

/-- [large_engine::check::ring::denominators]: loop 0:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.denominators_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (n : Std.Usize) (out : alloc.vec.Vec Clause0_L)
  (before : alloc.vec.Vec Clause0_L) :
  Result ((alloc.vec.Vec Clause0_L) × (alloc.vec.Vec Clause0_L))
  := do
  loop
    (fun (iter1, out1, before1) => check.ring.denominators_loop0.body CheckInst
      n iter1 out1 before1)
    (iter, out, before)

/-- [large_engine::check::ring::denominators]: loop body 2:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.ring.denominators_loop1.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (n : Std.Usize)
  (before : alloc.vec.Vec Clause0_L) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Clause0_L) (rest : Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L) × Clause0_L) (alloc.vec.Vec Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← n - 1#usize
    let i1 ← i - k
    let i2 ← n - 1#usize
    let i3 ← i2 - k
    let own ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L) out
        i3
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        before i1
    let t1 ← CheckInst.times rest t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        out i1
    let rest1 ← CheckInst.times rest own
    let out1 := index_mut_back t1
    ok (cont (iter1, out1, rest1))

/-- [large_engine::check::ring::denominators]: loop 2:
    Source: 'large-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.large_engine.check.ring.denominators_loop1
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (n : Std.Usize) (out : alloc.vec.Vec Clause0_L)
  (before : alloc.vec.Vec Clause0_L) (rest : Clause0_L) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  loop
    (fun (iter1, out1, rest1) => check.ring.denominators_loop1.body CheckInst n
      before iter1 out1 rest1)
    (iter, out, rest)

/-- [large_engine::check::ring::denominators]:
    Source: 'large-engine/src/check/ring.rs' -/
def _root_.large_engine.check.ring.denominators
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (CheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (n : Std.Usize) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  let t ← CheckInst.node 1#usize
  let out ←
    alloc.vec.from_elem CheckInst.SingleInst.coremarkerCopyInst.cloneInst t n
  let t1 ← CheckInst.node 1#usize
  let i ← n + 1#usize
  let before ←
    alloc.vec.from_elem CheckInst.SingleInst.coremarkerCopyInst.cloneInst t1 i
  let (out1, before1) ←
    check.ring.denominators_loop0 CheckInst { start := 0#usize, «end» := n } n
      out before
  let t2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
      before1 n
  let rest ← CheckInst.invert t2
  check.ring.denominators_loop1 CheckInst { start := 0#usize, «end» := n } n
    out1 before1 rest

end large_engine
