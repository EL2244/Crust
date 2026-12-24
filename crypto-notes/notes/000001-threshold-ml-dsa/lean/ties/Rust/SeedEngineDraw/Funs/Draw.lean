-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDraw.Types
import Rust.SeedEngineDraw.Funs.Program
import Rust.SeedEngineDraw.Funs.ProgramCovering
import Rust.SeedEngineDraw.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::draw::kernels::GROUP]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.kernels.GROUP : Std.Usize := 8#usize

/-- [seed_engine::draw::kernels::BLOCK]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.kernels.BLOCK : Std.Usize := 64#usize

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u16}::times_plus]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U16.Insts.Seed_engineDrawKernelsNumber.times_plus
  (self : Std.U16) (w : Std.U16) (sum : Std.U16) : Result Std.U16 := do
  let i ← lift (core.num.U16.wrapping_mul self w)
  ok (core.num.U16.wrapping_add sum i)

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u16}::wide]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U16.Insts.Seed_engineDrawKernelsNumber.wide
  (self : Std.U16) : Result Std.U64 := do
  ok (UScalar.cast .U64 self)

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u16}::cut]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U16.Insts.Seed_engineDrawKernelsNumber.cut
  (x : Std.U64) : Result Std.U16 := do
  ok (UScalar.cast .U16 x)

/-- Trait implementation: [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u16}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.U16.Insts.Seed_engineDrawKernelsNumber : draw.kernels.Number Std.U16 := {
  zeroizeDefaultIsZeroesInst := U16.Insts.ZeroizeDefaultIsZeroes
  cut := U16.Insts.Seed_engineDrawKernelsNumber.cut
  wide := U16.Insts.Seed_engineDrawKernelsNumber.wide
  times_plus := U16.Insts.Seed_engineDrawKernelsNumber.times_plus
}

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u32}::times_plus]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineDrawKernelsNumber.times_plus
  (self : Std.U32) (w : Std.U32) (sum : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_mul self w)
  ok (core.num.U32.wrapping_add sum i)

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u32}::wide]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineDrawKernelsNumber.wide
  (self : Std.U32) : Result Std.U64 := do
  ok (UScalar.cast .U64 self)

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u32}::cut]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineDrawKernelsNumber.cut
  (x : Std.U64) : Result Std.U32 := do
  ok (UScalar.cast .U32 x)

/-- Trait implementation: [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u32}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.U32.Insts.Seed_engineDrawKernelsNumber : draw.kernels.Number Std.U32 := {
  zeroizeDefaultIsZeroesInst := U32.Insts.ZeroizeDefaultIsZeroes
  cut := U32.Insts.Seed_engineDrawKernelsNumber.cut
  wide := U32.Insts.Seed_engineDrawKernelsNumber.wide
  times_plus := U32.Insts.Seed_engineDrawKernelsNumber.times_plus
}

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u64}::times_plus]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineDrawKernelsNumber.times_plus
  (self : Std.U64) (w : Std.U64) (sum : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_mul self w)
  ok (core.num.U64.wrapping_add sum i)

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u64}::wide]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineDrawKernelsNumber.wide
  (self : Std.U64) : Result Std.U64 := do
  ok self

/-- [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u64}::cut]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineDrawKernelsNumber.cut
  (x : Std.U64) : Result Std.U64 := do
  ok x

/-- Trait implementation: [seed_engine::draw::kernels::{impl seed_engine::draw::kernels::Number for u64}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.U64.Insts.Seed_engineDrawKernelsNumber : draw.kernels.Number Std.U64 := {
  zeroizeDefaultIsZeroesInst := U64.Insts.ZeroizeDefaultIsZeroes
  cut := U64.Insts.Seed_engineDrawKernelsNumber.cut
  wide := U64.Insts.Seed_engineDrawKernelsNumber.wide
  times_plus := U64.Insts.Seed_engineDrawKernelsNumber.times_plus
}

/-- [seed_engine::draw::kernels::spread]: loop body 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.spread_loop0_loop0.body
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (w : Array (Array Std.U64 8#usize) 8#usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array T W) M) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    T W) M) 8#usize)) (Array (Array (Array T W) M) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ← Array.index_usize w g
    let i ← Array.index_usize a c
    let t ← NumberInst.cut i
    let (a1, index_mut_back) ← Array.index_mut_usize out g
    let a2 := Array.repeat W t
    let a3 ← Array.update a1 c a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [seed_engine::draw::kernels::spread]: loop 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.spread_loop0_loop0
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U64 8#usize) 8#usize)
  (out : Array (Array (Array T W) M) 8#usize) (g : Std.Usize) :
  Result (Array (Array (Array T W) M) 8#usize)
  := do
  loop
    (fun (iter1, out1) => draw.kernels.spread_loop0_loop0.body NumberInst w g
      iter1 out1)
    (iter, out)

/-- [seed_engine::draw::kernels::spread]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.spread_loop0.body
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (w : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array T W) M) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    T W) M) 8#usize)) (Array (Array (Array T W) M) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let out1 ←
      draw.kernels.spread_loop0_loop0 NumberInst
        { start := 0#usize, «end» := M } w out g
    ok (cont (iter1, out1))

/-- [seed_engine::draw::kernels::spread]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.spread_loop0
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U64 8#usize) 8#usize)
  (out : Array (Array (Array T W) M) 8#usize) :
  Result (Array (Array (Array T W) M) 8#usize)
  := do
  loop
    (fun (iter1, out1) => draw.kernels.spread_loop0.body NumberInst w iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::kernels::spread]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.spread
  {T : Type} (M : Std.Usize) (W : Std.Usize) (NumberInst : draw.kernels.Number
  T) (w : Array (Array Std.U64 8#usize) 8#usize) :
  Result (Array (Array (Array T W) M) 8#usize)
  := do
  let t ← NumberInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let a := Array.repeat W t
  let a1 := Array.repeat M a
  let out := Array.repeat 8#usize a1
  draw.kernels.spread_loop0 NumberInst
    { start := 0#usize, «end» := draw.kernels.GROUP } w out

/-- [seed_engine::draw::kernels::add_lanes]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_lanes_loop.body
  {T : Type} {W : Std.Usize} (NumberInst : draw.kernels.Number T)
  (x : Array T W) (w : Array T W) (iter : core.ops.range.Range Std.Usize)
  (held : Array T W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array T W)) (Array T
    W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    let t ← Array.index_usize x i
    let t1 ← Array.index_usize w i
    let t2 ← Array.index_usize held i
    let t3 ← NumberInst.times_plus t t1 t2
    let a ← Array.update held i t3
    ok (cont (iter1, a))

/-- [seed_engine::draw::kernels::add_lanes]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_lanes_loop
  {T : Type} {W : Std.Usize} (NumberInst : draw.kernels.Number T)
  (iter : core.ops.range.Range Std.Usize) (held : Array T W) (x : Array T W)
  (w : Array T W) :
  Result (Array T W)
  := do
  loop
    (fun (iter1, held1) => draw.kernels.add_lanes_loop.body NumberInst x w
      iter1 held1)
    (iter, held)

/-- [seed_engine::draw::kernels::add_lanes]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.add_lanes
  {T : Type} {W : Std.Usize} (NumberInst : draw.kernels.Number T)
  (held : Array T W) (x : Array T W) (w : Array T W) :
  Result (Array T W)
  := do
  draw.kernels.add_lanes_loop NumberInst { start := 0#usize, «end» := W } held
    x w

/-- [seed_engine::draw::kernels::add_seed]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_seed_loop.body
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (x : Array T W) (w : Array (Array T W) M)
  (iter : core.ops.range.Range Std.Usize) (held : Array (Array T W) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array T W)
    M)) (Array (Array T W) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some c =>
    let (a, index_mut_back) ← Array.index_mut_usize held c
    let a1 ← Array.index_usize w c
    let a2 ← draw.kernels.add_lanes NumberInst a x a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [seed_engine::draw::kernels::add_seed]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_seed_loop
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (iter : core.ops.range.Range Std.Usize) (held : Array (Array T W) M)
  (x : Array T W) (w : Array (Array T W) M) :
  Result (Array (Array T W) M)
  := do
  loop
    (fun (iter1, held1) => draw.kernels.add_seed_loop.body NumberInst x w iter1
      held1)
    (iter, held)

/-- [seed_engine::draw::kernels::add_seed]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.add_seed
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (held : Array (Array T W) M) (x : Array T W) (w : Array (Array T W) M) :
  Result (Array (Array T W) M)
  := do
  draw.kernels.add_seed_loop NumberInst { start := 0#usize, «end» := M } held x
    w

/-- [seed_engine::draw::kernels::add_block]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_block_loop0.body
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (sums : Slice T) (iter : core.ops.range.Range Std.Usize)
  (held : Array (Array T W) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array T W)
    M)) (Array (Array T W) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some c =>
    let (a, index_mut_back) ← Array.index_mut_usize held c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ← W * c
    let i1 ← c + 1#usize
    let i2 ← W * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        T) sums { start := i, «end» := i2 }
    let s2 ←
      core.slice.Slice.copy_from_slice
        NumberInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::draw::kernels::add_block]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_block_loop0
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (iter : core.ops.range.Range Std.Usize) (sums : Slice T)
  (held : Array (Array T W) M) :
  Result (Array (Array T W) M)
  := do
  loop
    (fun (iter1, held1) => draw.kernels.add_block_loop0.body NumberInst sums
      iter1 held1)
    (iter, held)

/-- [seed_engine::draw::kernels::add_block]: loop body 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_block_loop1.body
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (all : Slice (Array T W)) (step : Std.Usize)
  (w : Array (Array (Array T W) M) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (held : Array (Array T W) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array T W)
    M)) (Array (Array T W) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some g =>
    let i ← g * step
    let «from» ← Slice.index_usize all i
    let a ← Array.index_usize w g
    let held1 ← draw.kernels.add_seed NumberInst held «from» a
    ok (cont (iter1, held1))

/-- [seed_engine::draw::kernels::add_block]: loop 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_block_loop1
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (iter : core.ops.range.Range Std.Usize) (all : Slice (Array T W))
  (step : Std.Usize) (w : Array (Array (Array T W) M) 8#usize)
  (held : Array (Array T W) M) :
  Result (Array (Array T W) M)
  := do
  loop
    (fun (iter1, held1) => draw.kernels.add_block_loop1.body NumberInst all
      step w iter1 held1)
    (iter, held)

/-- [seed_engine::draw::kernels::add_block]: loop body 2:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_block_loop2.body
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (held : Array (Array T W) M) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let i ← W * c
    let i1 ← c + 1#usize
    let i2 ← W * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice T) sums
        { start := i, «end» := i2 }
    let a ← Array.index_usize held c
    let s1 ← lift (Array.to_slice a)
    let s2 ←
      core.slice.Slice.copy_from_slice
        NumberInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s s1
    let sums1 := index_mut_back s2
    ok (cont (iter1, sums1))

/-- [seed_engine::draw::kernels::add_block]: loop 2:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_block_loop2
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (iter : core.ops.range.Range Std.Usize) (sums : Slice T)
  (held : Array (Array T W) M) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, sums1) => draw.kernels.add_block_loop2.body NumberInst held
      iter1 sums1)
    (iter, sums)

/-- [seed_engine::draw::kernels::add_block]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.add_block
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (sums : Slice T) (all : Slice (Array T W)) (step : Std.Usize)
  (w : Array (Array (Array T W) M) 8#usize) :
  Result (Slice T)
  := do
  let t ← NumberInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let a := Array.repeat W t
  let held := Array.repeat M a
  let held1 ←
    draw.kernels.add_block_loop0 NumberInst { start := 0#usize, «end» := M }
      sums held
  let held2 ←
    draw.kernels.add_block_loop1 NumberInst
      { start := 0#usize, «end» := draw.kernels.GROUP } all step w held1
  draw.kernels.add_block_loop2 NumberInst { start := 0#usize, «end» := M } sums
    held2

/-- [seed_engine::draw::kernels::add_blocks]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_blocks_loop.body
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (all : Slice (Array T W)) (step : Std.Usize)
  (w : Array (Array (Array T W) M) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some b =>
    let i ← M * W
    let i1 ← i * b
    let i2 ← M * W
    let i3 ← b + 1#usize
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice T) sums
        { start := i1, «end» := i4 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array T W)) all
        { start := b }
    let s2 ← draw.kernels.add_block NumberInst s s1 step w
    let sums1 := index_mut_back s2
    ok (cont (iter1, sums1))

/-- [seed_engine::draw::kernels::add_blocks]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_blocks_loop
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (iter : core.ops.range.Range Std.Usize) (sums : Slice T)
  (all : Slice (Array T W)) (step : Std.Usize)
  (w : Array (Array (Array T W) M) 8#usize) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, sums1) => draw.kernels.add_blocks_loop.body NumberInst all
      step w iter1 sums1)
    (iter, sums)

/-- [seed_engine::draw::kernels::add_blocks]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.add_blocks
  {T : Type} {M : Std.Usize} {W : Std.Usize} (NumberInst : draw.kernels.Number
  T) (sums : Slice T) (all : Slice (Array T W)) (step : Std.Usize)
  (w : Array (Array (Array T W) M) 8#usize) (blocks : Std.Usize) :
  Result (Slice T)
  := do
  draw.kernels.add_blocks_loop NumberInst { start := 0#usize, «end» := blocks }
    sums all step w

/-- [seed_engine::draw::kernels::narrow]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.narrow
  {T : Type} (M : Std.Usize) (W : Std.Usize) (NumberInst : draw.kernels.Number
  T) (sums : Slice T) (x : Slice T) (room : Std.Usize)
  (w : Array (Array Std.U64 8#usize) 8#usize) (count : Std.Usize) :
  Result (Slice T)
  := do
  let (s, _) ← core.slice.Slice.as_chunks W x
  let i ← room / W
  let a ← draw.kernels.spread M W NumberInst w
  let i1 ← core.num.Usize.div_ceil count W
  draw.kernels.add_blocks NumberInst sums s i a i1

/-- [seed_engine::draw::kernels::SIDE]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.kernels.SIDE : Std.Usize := 16#usize

/-- [seed_engine::draw::kernels::{impl core::clone::Clone for seed_engine::draw::kernels::Cell}::clone]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Cell.Insts.CoreCloneClone.clone
  (self : draw.kernels.Cell) : Result draw.kernels.Cell := do
  ok self

/-- Trait implementation: [seed_engine::draw::kernels::{impl core::clone::Clone for seed_engine::draw::kernels::Cell}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Cell.Insts.CoreCloneClone : core.clone.Clone draw.kernels.Cell
  := {
  clone := draw.kernels.Cell.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::draw::kernels::{impl core::marker::Copy for seed_engine::draw::kernels::Cell}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Cell.Insts.CoreMarkerCopy : core.marker.Copy draw.kernels.Cell
  := {
  cloneInst := draw.kernels.Cell.Insts.CoreCloneClone
}

/-- [seed_engine::draw::kernels::{impl core::default::Default for seed_engine::draw::kernels::Cell}::default]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Cell.Insts.CoreDefaultDefault.default
  : Result draw.kernels.Cell := do
  let a ← core.default.DefaultArray.default 16#usize core.default.DefaultU64
  let a1 ← core.default.DefaultArray.default 16#usize core.default.DefaultU16
  let a2 ← core.default.DefaultArray.default 16#usize core.default.DefaultU16
  ok { all := a, high := a1, low := a2 }

/-- Trait implementation: [seed_engine::draw::kernels::{impl core::default::Default for seed_engine::draw::kernels::Cell}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Cell.Insts.CoreDefaultDefault : core.default.Default
  draw.kernels.Cell := {
  default := draw.kernels.Cell.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::draw::kernels::{impl zeroize::DefaultIsZeroes for seed_engine::draw::kernels::Cell}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Cell.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  draw.kernels.Cell := {
  coremarkerCopyInst := draw.kernels.Cell.Insts.CoreMarkerCopy
  coredefaultDefaultInst := draw.kernels.Cell.Insts.CoreDefaultDefault
}

/-- [seed_engine::draw::kernels::{impl core::clone::Clone for seed_engine::draw::kernels::Total}::clone]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Total.Insts.CoreCloneClone.clone
  (self : draw.kernels.Total) : Result draw.kernels.Total := do
  ok self

/-- Trait implementation: [seed_engine::draw::kernels::{impl core::clone::Clone for seed_engine::draw::kernels::Total}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Total.Insts.CoreCloneClone : core.clone.Clone
  draw.kernels.Total := {
  clone := draw.kernels.Total.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::draw::kernels::{impl core::marker::Copy for seed_engine::draw::kernels::Total}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Total.Insts.CoreMarkerCopy : core.marker.Copy
  draw.kernels.Total := {
  cloneInst := draw.kernels.Total.Insts.CoreCloneClone
}

/-- [seed_engine::draw::kernels::{impl core::default::Default for seed_engine::draw::kernels::Total}::default]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Total.Insts.CoreDefaultDefault.default
  : Result draw.kernels.Total := do
  let a ← core.default.DefaultArray.default 16#usize core.default.DefaultU64
  let a1 ← core.default.DefaultArray.default 16#usize core.default.DefaultU16
  ok { all := a, high := a1 }

/-- Trait implementation: [seed_engine::draw::kernels::{impl core::default::Default for seed_engine::draw::kernels::Total}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Total.Insts.CoreDefaultDefault : core.default.Default
  draw.kernels.Total := {
  default := draw.kernels.Total.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::draw::kernels::{impl zeroize::DefaultIsZeroes for seed_engine::draw::kernels::Total}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Total.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  draw.kernels.Total := {
  coremarkerCopyInst := draw.kernels.Total.Insts.CoreMarkerCopy
  coredefaultDefaultInst := draw.kernels.Total.Insts.CoreDefaultDefault
}

/-- [seed_engine::draw::kernels::{seed_engine::draw::kernels::Total}::lane]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Total.lane
  (self : draw.kernels.Total) (l : Std.Usize) : Result Std.U64 := do
  let i ← Array.index_usize self.all l
  let i1 ← l % 4#usize
  let i2 ← 4#usize * i1
  let i3 ← l / 4#usize
  let i4 ← i2 + i3
  let i5 ← Array.index_usize self.high i4
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← i6 <<< 32#i32
  ok (core.num.U64.wrapping_add i i7)

/-- [seed_engine::draw::kernels::add_cross]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_cross_loop.body
  (x : draw.kernels.Cell) (w : draw.kernels.Factor)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize x.low i
    let i2 ← Array.index_usize w.high i
    let i3 ← lift (core.num.U16.wrapping_mul i1 i2)
    let i4 ← Array.index_usize x.high i
    let i5 ← Array.index_usize w.low i
    let i6 ← lift (core.num.U16.wrapping_mul i4 i5)
    let both ← lift (core.num.U16.wrapping_add i3 i6)
    let i7 ← Array.index_usize sums i
    let i8 ← lift (core.num.U16.wrapping_add i7 both)
    let a ← Array.update sums i i8
    ok (cont (iter1, a))

/-- [seed_engine::draw::kernels::add_cross]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_cross_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 16#usize)
  (x : draw.kernels.Cell) (w : draw.kernels.Factor) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, sums1) => draw.kernels.add_cross_loop.body x w iter1 sums1)
    (iter, sums)

/-- [seed_engine::draw::kernels::add_cross]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.add_cross
  (sums : Array Std.U16 16#usize) (x : draw.kernels.Cell)
  (w : draw.kernels.Factor) :
  Result (Array Std.U16 16#usize)
  := do
  draw.kernels.add_cross_loop { start := 0#usize, «end» := draw.kernels.SIDE }
    sums x w

/-- [seed_engine::draw::kernels::add_halves]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_halves_loop.body
  (x : Array Std.U64 16#usize) (half : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i % 4#usize
    let i5 ← Array.index_usize half i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← lift (UScalar.cast .U64 i6)
    let product ← lift (core.num.U64.wrapping_mul i3 i7)
    let i8 ← Array.index_usize sums i
    let i9 ← lift (core.num.U64.wrapping_add i8 product)
    let a ← Array.update sums i i9
    ok (cont (iter1, a))

/-- [seed_engine::draw::kernels::add_halves]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_halves_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 16#usize)
  (x : Array Std.U64 16#usize) (half : Array Std.U64 4#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, sums1) => draw.kernels.add_halves_loop.body x half iter1
      sums1)
    (iter, sums)

/-- [seed_engine::draw::kernels::add_halves]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.add_halves
  (sums : Array Std.U64 16#usize) (x : Array Std.U64 16#usize)
  (half : Array Std.U64 4#usize) :
  Result (Array Std.U64 16#usize)
  := do
  draw.kernels.add_halves_loop { start := 0#usize, «end» := draw.kernels.SIDE }
    sums x half

/-- [seed_engine::draw::kernels::{seed_engine::draw::kernels::Total}::add]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Total.add
  (self : draw.kernels.Total) (x : draw.kernels.Cell) (w : draw.kernels.Factor)
  :
  Result draw.kernels.Total
  := do
  let a ← draw.kernels.add_halves self.all x.all w.half
  let a1 ← draw.kernels.add_cross self.high x w
  ok { all := a, high := a1 }

/-- [seed_engine::draw::kernels::{impl core::clone::Clone for seed_engine::draw::kernels::Factor}::clone]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Factor.Insts.CoreCloneClone.clone
  (self : draw.kernels.Factor) : Result draw.kernels.Factor := do
  ok self

/-- Trait implementation: [seed_engine::draw::kernels::{impl core::clone::Clone for seed_engine::draw::kernels::Factor}]
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.Factor.Insts.CoreCloneClone : core.clone.Clone
  draw.kernels.Factor := {
  clone := draw.kernels.Factor.Insts.CoreCloneClone.clone
}

/-- [seed_engine::draw::kernels::{impl core::default::Default for seed_engine::draw::kernels::Factor}::default]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.Factor.Insts.CoreDefaultDefault.default
  : Result draw.kernels.Factor := do
  let a ← core.default.DefaultArray.default 4#usize core.default.DefaultU64
  let a1 ← core.default.DefaultArray.default 16#usize core.default.DefaultU16
  let a2 ← core.default.DefaultArray.default 16#usize core.default.DefaultU16
  ok { half := a, high := a1, low := a2 }

/-- [seed_engine::draw::kernels::quarters]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.quarters_loop0.body
  (w : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := i1, «end» := i3 }
    let i4 ← Array.index_usize w i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let bytes1 := index_mut_back s2
    ok (cont (iter1, bytes1))

/-- [seed_engine::draw::kernels::quarters]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.quarters_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U64 4#usize)
  (bytes : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, bytes1) => draw.kernels.quarters_loop0.body w iter1 bytes1)
    (iter, bytes)

/-- [seed_engine::draw::kernels::quarters]: loop body 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.quarters_loop1.body
  (bytes : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U16 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize bytes i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize bytes i4
    let i6 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i2, i5 ]))
    let a ← Array.update out i i6
    ok (cont (iter1, a))

/-- [seed_engine::draw::kernels::quarters]: loop 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.quarters_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (out : Array Std.U16 16#usize) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, out1) => draw.kernels.quarters_loop1.body bytes iter1 out1)
    (iter, out)

/-- [seed_engine::draw::kernels::quarters]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.quarters
  (w : Array Std.U64 4#usize) : Result (Array Std.U16 16#usize) := do
  let bytes := Array.repeat 32#usize 0#u8
  let out := Array.repeat 16#usize 0#u16
  let bytes1 ←
    draw.kernels.quarters_loop0 { start := 0#usize, «end» := 4#usize } w bytes
  draw.kernels.quarters_loop1 { start := 0#usize, «end» := draw.kernels.SIDE }
    bytes1 out

/-- [seed_engine::draw::kernels::cell]: loop body 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.cell_loop0_loop0.body
  (x : Array Std.U64 16#usize) (k1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U64 4#usize)
  (high : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × (Array Std.U64 4#usize)) ((Array Std.U64 4#usize) × (Array
    Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← 4#usize * k1
    let i2 ← i1 + i
    let i3 ← Array.index_usize x i2
    let i4 ← lift (i3 &&& 65535#u64)
    let i5 ← 16#usize * k1
    let i6 ← i4 <<< i5
    let i7 ← Array.index_usize low i
    let i8 ← lift (i7 ||| i6)
    let a ← Array.update low i i8
    let i9 ← 4#usize * k1
    let i10 ← i9 + i
    let i11 ← Array.index_usize x i10
    let i12 ← i11 >>> 32#i32
    let i13 ← lift (i12 &&& 65535#u64)
    let i14 ← 16#usize * k1
    let i15 ← i13 <<< i14
    let i16 ← Array.index_usize high i
    let i17 ← lift (i16 ||| i15)
    let a1 ← Array.update high i i17
    ok (cont (iter1, a, a1))

/-- [seed_engine::draw::kernels::cell]: loop 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.cell_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 16#usize)
  (low : Array Std.U64 4#usize) (high : Array Std.U64 4#usize) (k1 : Std.Usize)
  :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, low1, high1) => draw.kernels.cell_loop0_loop0.body x k1 iter1
      low1 high1)
    (iter, low, high)

/-- [seed_engine::draw::kernels::cell]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.cell_loop0.body
  (x : Array Std.U64 16#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Array Std.U64 4#usize) (high : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × (Array Std.U64 4#usize)) ((Array Std.U64 4#usize) × (Array
    Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some k1 =>
    let (low1, high1) ←
      draw.kernels.cell_loop0_loop0 { start := 0#usize, «end» := 4#usize } x
        low high k1
    ok (cont (iter1, low1, high1))

/-- [seed_engine::draw::kernels::cell]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.cell_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 16#usize)
  (low : Array Std.U64 4#usize) (high : Array Std.U64 4#usize) :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, low1, high1) => draw.kernels.cell_loop0.body x iter1 low1
      high1)
    (iter, low, high)

/-- [seed_engine::draw::kernels::cell]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.cell
  (x : Array Std.U64 16#usize) : Result draw.kernels.Cell := do
  let low := Array.repeat 4#usize 0#u64
  let high := Array.repeat 4#usize 0#u64
  let (low1, high1) ←
    draw.kernels.cell_loop0 { start := 0#usize, «end» := 4#usize } x low high
  let a ← draw.kernels.quarters high1
  let a1 ← draw.kernels.quarters low1
  ok { all := x, high := a, low := a1 }

/-- [seed_engine::draw::kernels::split_blocks]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.split_blocks_loop.body
  (g : Std.Usize) (x : Slice (Array Std.U64 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (cells : Slice (Array draw.kernels.Cell 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    draw.kernels.Cell 8#usize))) (Slice (Array draw.kernels.Cell 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some b =>
    let a ← Slice.index_usize x b
    let c ← draw.kernels.cell a
    let (a1, index_mut_back) ← Slice.index_mut_usize cells b
    let a2 ← Array.update a1 g c
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [seed_engine::draw::kernels::split_blocks]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.split_blocks_loop
  (iter : core.ops.range.Range Std.Usize)
  (cells : Slice (Array draw.kernels.Cell 8#usize)) (g : Std.Usize)
  (x : Slice (Array Std.U64 16#usize)) :
  Result (Slice (Array draw.kernels.Cell 8#usize))
  := do
  loop
    (fun (iter1, cells1) => draw.kernels.split_blocks_loop.body g x iter1
      cells1)
    (iter, cells)

/-- [seed_engine::draw::kernels::split_blocks]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.split_blocks
  (cells : Slice (Array draw.kernels.Cell 8#usize)) (g : Std.Usize)
  (x : Slice (Array Std.U64 16#usize)) (blocks : Std.Usize) :
  Result (Slice (Array draw.kernels.Cell 8#usize))
  := do
  draw.kernels.split_blocks_loop { start := 0#usize, «end» := blocks } cells g
    x

/-- [seed_engine::draw::kernels::split]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.split
  (cells : Slice (Array draw.kernels.Cell 8#usize)) (g : Std.Usize)
  (x : Slice Std.U64) (count : Std.Usize) :
  Result (Slice (Array draw.kernels.Cell 8#usize))
  := do
  let (s, _) ← core.slice.Slice.as_chunks 16#usize x
  let i ← core.num.Usize.div_ceil count draw.kernels.SIDE
  draw.kernels.split_blocks cells g s i

/-- [seed_engine::draw::kernels::factors]: loop body 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.factors_loop0_loop0.body
  {M : Std.Usize} (w : Array (Array Std.U64 8#usize) 8#usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array draw.kernels.Factor 8#usize) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    draw.kernels.Factor 8#usize) M)) (Array (Array draw.kernels.Factor 8#usize)
    M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ← Array.index_usize w g
    let v ← Array.index_usize a c
    let a1 := Array.repeat 4#usize v
    let i ← v >>> 32#i32
    let i1 ← lift (UScalar.cast .U16 i)
    let a2 := Array.repeat 16#usize i1
    let i2 ← lift (UScalar.cast .U16 v)
    let a3 := Array.repeat 16#usize i2
    let (a4, index_mut_back) ← Array.index_mut_usize out c
    let a5 ←
      Array.update a4 g ({ half := a1, high := a2, low := a3 } :
        draw.kernels.Factor)
    let a6 := index_mut_back a5
    ok (cont (iter1, a6))

/-- [seed_engine::draw::kernels::factors]: loop 1:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.factors_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U64 8#usize) 8#usize)
  (out : Array (Array draw.kernels.Factor 8#usize) M) (g : Std.Usize) :
  Result (Array (Array draw.kernels.Factor 8#usize) M)
  := do
  loop
    (fun (iter1, out1) => draw.kernels.factors_loop0_loop0.body w g iter1 out1)
    (iter, out)

/-- [seed_engine::draw::kernels::factors]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.factors_loop0.body
  {M : Std.Usize} (w : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array draw.kernels.Factor 8#usize) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    draw.kernels.Factor 8#usize) M)) (Array (Array draw.kernels.Factor 8#usize)
    M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let out1 ←
      draw.kernels.factors_loop0_loop0 { start := 0#usize, «end» := M } w out g
    ok (cont (iter1, out1))

/-- [seed_engine::draw::kernels::factors]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.factors_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U64 8#usize) 8#usize)
  (out : Array (Array draw.kernels.Factor 8#usize) M) :
  Result (Array (Array draw.kernels.Factor 8#usize) M)
  := do
  loop
    (fun (iter1, out1) => draw.kernels.factors_loop0.body w iter1 out1)
    (iter, out)

/-- [seed_engine::draw::kernels::factors]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.factors
  (M : Std.Usize) (w : Array (Array Std.U64 8#usize) 8#usize) :
  Result (Array (Array draw.kernels.Factor 8#usize) M)
  := do
  let f ← draw.kernels.Factor.Insts.CoreDefaultDefault.default
  let a := Array.repeat 8#usize f
  let out := Array.repeat M a
  draw.kernels.factors_loop0 { start := 0#usize, «end» := draw.kernels.GROUP }
    w out

/-- [seed_engine::draw::kernels::add_pair]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_pair_loop.body
  («from» : Array (Array draw.kernels.Cell 8#usize) 2#usize)
  (w : Array draw.kernels.Factor 8#usize)
  (iter : core.ops.range.Range Std.Usize) (first : draw.kernels.Total)
  (second : draw.kernels.Total) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.kernels.Total ×
    draw.kernels.Total) (draw.kernels.Total × draw.kernels.Total))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second))
  | some step =>
    let i ← core.hint.black_box step
    let g ← i % draw.kernels.GROUP
    let a ← Array.index_usize «from» 0#usize
    let c ← Array.index_usize a g
    let f ← Array.index_usize w g
    let first1 ← draw.kernels.Total.add first c f
    let a1 ← Array.index_usize «from» 1#usize
    let c1 ← Array.index_usize a1 g
    let f1 ← Array.index_usize w g
    let second1 ← draw.kernels.Total.add second c1 f1
    ok (cont (iter1, first1, second1))

/-- [seed_engine::draw::kernels::add_pair]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_pair_loop
  (iter : core.ops.range.Range Std.Usize)
  («from» : Array (Array draw.kernels.Cell 8#usize) 2#usize)
  (w : Array draw.kernels.Factor 8#usize) (first : draw.kernels.Total)
  (second : draw.kernels.Total) :
  Result (draw.kernels.Total × draw.kernels.Total)
  := do
  loop
    (fun (iter1, first1, second1) => draw.kernels.add_pair_loop.body «from» w
      iter1 first1 second1)
    (iter, first, second)

/-- [seed_engine::draw::kernels::add_pair]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.add_pair
  (M : Std.Usize) («to» : Slice draw.kernels.Total)
  («from» : Array (Array draw.kernels.Cell 8#usize) 2#usize)
  (w : Array draw.kernels.Factor 8#usize) (c : Std.Usize) :
  Result (Slice draw.kernels.Total)
  := do
  let first ← Slice.index_usize «to» c
  let i ← M + c
  let second ← Slice.index_usize «to» i
  let (first1, second1) ←
    draw.kernels.add_pair_loop
      { start := 0#usize, «end» := draw.kernels.GROUP } «from» w first second
  let to1 ← Slice.update «to» c first1
  let i1 ← M + c
  Slice.update to1 i1 second1

/-- [seed_engine::draw::kernels::add_pairs]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_pairs_loop.body
  {M : Std.Usize} («from» : Array (Array draw.kernels.Cell 8#usize) 2#usize)
  (w : Array (Array draw.kernels.Factor 8#usize) M)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice draw.kernels.Total) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    draw.kernels.Total)) (Slice draw.kernels.Total))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let a ← Array.index_usize w c
    let to1 ← draw.kernels.add_pair M «to» «from» a c
    ok (cont (iter1, to1))

/-- [seed_engine::draw::kernels::add_pairs]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_pairs_loop
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  («to» : Slice draw.kernels.Total)
  («from» : Array (Array draw.kernels.Cell 8#usize) 2#usize)
  (w : Array (Array draw.kernels.Factor 8#usize) M) :
  Result (Slice draw.kernels.Total)
  := do
  loop
    (fun (iter1, to1) => draw.kernels.add_pairs_loop.body «from» w iter1 to1)
    (iter, «to»)

/-- [seed_engine::draw::kernels::add_pairs]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.add_pairs
  {M : Std.Usize} («to» : Slice draw.kernels.Total)
  («from» : Array (Array draw.kernels.Cell 8#usize) 2#usize)
  (w : Array (Array draw.kernels.Factor 8#usize) M) :
  Result (Slice draw.kernels.Total)
  := do
  draw.kernels.add_pairs_loop { start := 0#usize, «end» := M } «to» «from» w

/-- [seed_engine::draw::kernels::add_wide]: loop body 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.kernels.add_wide_loop.body
  {M : Std.Usize} (x : Slice (Array (Array draw.kernels.Cell 8#usize) 2#usize))
  (w : Array (Array draw.kernels.Factor 8#usize) M)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice draw.kernels.Total) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    draw.kernels.Total)) (Slice draw.kernels.Total))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some b =>
    let i ← 2#usize * M
    let i1 ← i * b
    let i2 ← 2#usize * M
    let i3 ← b + 1#usize
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice draw.kernels.Total) sums
        { start := i1, «end» := i4 }
    let a ← Slice.index_usize x b
    let s1 ← draw.kernels.add_pairs s a w
    let sums1 := index_mut_back s1
    ok (cont (iter1, sums1))

/-- [seed_engine::draw::kernels::add_wide]: loop 0:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.kernels.add_wide_loop
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Slice draw.kernels.Total)
  (x : Slice (Array (Array draw.kernels.Cell 8#usize) 2#usize))
  (w : Array (Array draw.kernels.Factor 8#usize) M) :
  Result (Slice draw.kernels.Total)
  := do
  loop
    (fun (iter1, sums1) => draw.kernels.add_wide_loop.body x w iter1 sums1)
    (iter, sums)

/-- [seed_engine::draw::kernels::add_wide]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
@[reducible]
def _root_.seed_engine.draw.kernels.add_wide
  {M : Std.Usize} (sums : Slice draw.kernels.Total)
  (x : Slice (Array (Array draw.kernels.Cell 8#usize) 2#usize))
  (w : Array (Array draw.kernels.Factor 8#usize) M) (pairs : Std.Usize) :
  Result (Slice draw.kernels.Total)
  := do
  draw.kernels.add_wide_loop { start := 0#usize, «end» := pairs } sums x w

/-- [seed_engine::draw::kernels::wide]:
    Source: 'seed-engine/src/draw/kernels.rs' -/
def _root_.seed_engine.draw.kernels.wide
  (M : Std.Usize) (sums : Slice draw.kernels.Total)
  (x : Slice (Array draw.kernels.Cell 8#usize))
  (w : Array (Array Std.U64 8#usize) 8#usize) (count : Std.Usize) :
  Result (Slice draw.kernels.Total)
  := do
  let (s, _) ← core.slice.Slice.as_chunks 2#usize x
  let a ← draw.kernels.factors M w
  let i ← 2#usize * draw.kernels.SIDE
  let i1 ← core.num.Usize.div_ceil count i
  draw.kernels.add_wide sums s a i1

/-- [seed_engine::draw::large::MOST]
    Source: 'seed-engine/src/draw/large.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.large.MOST : Result Std.Usize := 1#usize <<< 14#i32

/-- [seed_engine::draw::large::SPAN]
    Source: 'seed-engine/src/draw/large.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.large.SPAN : Result Std.Usize := draw.large.MOST

/-- [seed_engine::draw::large::{impl seed_engine::ext::Sink for seed_engine::draw::large::Strings}::take]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.Strings.Insts.Seed_engineExtSink.take_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← lanes.word bytes i
    let s ← Slice.update «to» i i1
    ok (cont (iter1, s))

/-- [seed_engine::draw::large::{impl seed_engine::ext::Sink for seed_engine::draw::large::Strings}::take]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.Strings.Insts.Seed_engineExtSink.take_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) =>
      draw.large.Strings.Insts.Seed_engineExtSink.take_loop.body bytes iter1
      to1)
    (iter, «to»)

/-- [seed_engine::draw::large::{impl seed_engine::ext::Sink for seed_engine::draw::large::Strings}::take]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.Strings.Insts.Seed_engineExtSink.take
  (self : draw.large.Strings) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result draw.large.Strings
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self
  let i ← 2#usize * «at»
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) v { start := i }
  let i1 := Slice.len bytes
  let i2 ← i1 / 8#usize
  let («to», index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := i2 }
  let i3 := Slice.len «to»
  let to1 ←
    draw.large.Strings.Insts.Seed_engineExtSink.take_loop
      { start := 0#usize, «end» := i3 } bytes «to»
  let s1 := index_mut_back1 to1
  let v1 := index_mut_back s1
  let z := deref_mut_back v1
  ok z

/-- Trait implementation: [seed_engine::draw::large::{impl seed_engine::ext::Sink for seed_engine::draw::large::Strings}]
    Source: 'seed-engine/src/draw/large.rs' -/
@[reducible]
def _root_.seed_engine.draw.large.Strings.Insts.Seed_engineExtSink : ext.Sink draw.large.Strings
  := {
  take := draw.large.Strings.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::draw::large::product]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.product_loop.body
  (factors : Slice Std.U64) (left : Std.U32) (weight : Std.U64) :
  Result (ControlFlow (Std.U32 × Std.U64) Std.U64)
  := do
  if left != 0#u32
  then
    let i ← core.num.U32.trailing_zeros left
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Slice.index_usize factors i1
    let weight1 ← large.mul weight i2
    let i3 ← left - 1#u32
    let left1 ← lift (left &&& i3)
    ok (cont (left1, weight1))
  else ok (done weight)

/-- [seed_engine::draw::large::product]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.product_loop
  (factors : Slice Std.U64) (left : Std.U32) (weight : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (left1, weight1) => draw.large.product_loop.body factors left1
      weight1)
    (left, weight)

/-- [seed_engine::draw::large::product]:
    Source: 'seed-engine/src/draw/large.rs' -/
@[reducible]
def _root_.seed_engine.draw.large.product
  (factors : Slice Std.U64) (set : Std.U32) : Result Std.U64 := do
  draw.large.product_loop factors set 1#u64

/-- [seed_engine::draw::large::weights]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.weights_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some u =>
    let i1 ← 1#u32 <<< u
    let i2 ← large.phi i1 i
    let factors1 ← alloc.vec.Vec.push factors i2
    ok (cont (iter1, factors1))

/-- [seed_engine::draw::large::weights]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (factors : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, factors1) => draw.large.weights_loop0.body i iter1 factors1)
    (iter, factors)

/-- [seed_engine::draw::large::weights]: loop body 1:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.weights_loop1.body
  (v : alloc.vec.Vec Std.U32) (factors : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let s := alloc.vec.Vec.deref factors
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    let i1 ← draw.large.product s i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [seed_engine::draw::large::weights]: loop 1:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.weights_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (factors : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.large.weights_loop1.body v factors iter1 out1)
    (iter, out)

/-- [seed_engine::draw::large::weights]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.weights
  (keys1 : keys.Keys) : Result (alloc.vec.Vec Std.U64) := do
  let i := alloc.vec.Vec.len keys1.sets
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let factors ←
    draw.large.weights_loop0 { start := 0#usize, «end» := keys1.terms.n }
      keys1.me (alloc.vec.Vec.new Std.U64)
  let i1 := alloc.vec.Vec.len keys1.sets
  draw.large.weights_loop1 { start := 0#usize, «end» := i1 } keys1.sets factors
    out

/-- [seed_engine::draw::large::mend]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.mend_loop0.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize) («over» : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize x i
    let i3 ← large.ROOM
    let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
    let i5 ← lift (~~~ i4)
    let i6 ← lift (i1 &&& i5)
    let over1 ← lift («over» ||| i6)
    ok (cont (iter1, over1))

/-- [seed_engine::draw::large::mend]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.mend_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) («over» : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => draw.large.mend_loop0.body x iter1 over1)
    (iter, «over»)

/-- [seed_engine::draw::large::mend]: loop body 1:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.mend_loop1.body
  (long1 : keys.Long) (key : Array Std.U8 64#usize) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← large.ROOM
    let b ← ct.open core.core.marker.CopyBool (i1 >= i2)
    if b
    then
      let i3 ← 4#usize * block
      let i4 ← 2#usize * i
      let i5 ← i3 + i4
      let i6 ← large.ROOM
      let i7 ← long.spare_under long1 key i5 i6
      let s ← Slice.update x i i7
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [seed_engine::draw::large::mend]: loop 1:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.mend_loop1
  (iter : core.ops.range.Range Std.Usize) (long1 : keys.Long)
  (key : Array Std.U8 64#usize) (block : Std.Usize) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => draw.large.mend_loop1.body long1 key block iter1 x1)
    (iter, x)

/-- [seed_engine::draw::large::mend]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.mend
  (long1 : keys.Long) (key : Array Std.U8 64#usize) (block : Std.Usize)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  let «over» ← draw.large.mend_loop0 { start := 0#usize, «end» := i } x 0#u64
  let i1 ← «over» >>> 63#i32
  let i2 ← ct.open core.marker.CopyU64 i1
  let i3 ← if i2 = 1#u64
           then ok (Slice.len x)
           else ok 0#usize
  draw.large.mend_loop1 { start := 0#usize, «end» := i3 } long1 key block x

/-- [seed_engine::draw::large::add]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.add_loop.body
  (x : Slice Std.U64) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (UScalar.cast .U128 weight)
    let i5 ← lift (core.num.U128.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U128.wrapping_add i1 i5)
    let s ← Slice.update sums i i6
    ok (cont (iter1, s))

/-- [seed_engine::draw::large::add]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.add_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (x : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1) => draw.large.add_loop.body x weight iter1 sums1)
    (iter, sums)

/-- [seed_engine::draw::large::add]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.add
  (sums : Slice Std.U128) (x : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len x
  draw.large.add_loop { start := 0#usize, «end» := i } sums x weight

/-- [seed_engine::draw::large::shorten]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.shorten_loop.body
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← large.reduce_long i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let s ← Slice.update sums i i3
    ok (cont (iter1, s))

/-- [seed_engine::draw::large::shorten]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.shorten_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1) => draw.large.shorten_loop.body iter1 sums1)
    (iter, sums)

/-- [seed_engine::draw::large::shorten]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.shorten (sums : Slice Std.U128) : Result (Slice Std.U128) := do
  let i := Slice.len sums
  draw.large.shorten_loop { start := 0#usize, «end» := i } sums

/-- [seed_engine::draw::large::reduce]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.reduce_loop.body
  (sums : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← large.reduce_long i1
    let s ← Slice.update x i i2
    ok (cont (iter1, s))

/-- [seed_engine::draw::large::reduce]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (sums : Slice Std.U128) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => draw.large.reduce_loop.body sums iter1 x1)
    (iter, x)

/-- [seed_engine::draw::large::reduce]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.reduce
  (x : Slice Std.U64) (sums : Slice Std.U128) : Result (Slice Std.U64) := do
  let i := Slice.len x
  draw.large.reduce_loop { start := 0#usize, «end» := i } x sums

/-- [seed_engine::draw::large::run]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.run_loop.body
  (long1 : keys.Long) (first : Std.Usize) (blocks : Std.Usize)
  (streams : Slice (Array Std.U8 64#usize)) (weights : Slice Std.U64)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (reader : long.Reader) (x : draw.large.Strings) (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × long.Reader ×
    draw.large.Strings × (Slice Std.U128)) (long.Reader × draw.large.Strings ×
    (Slice Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reader, x, sums))
  | some «at» =>
    let a ← Slice.index_usize streams «at»
    let (reader1, x1) ←
      long.Reader.pour draw.large.Strings.Insts.Seed_engineExtSink reader a
        first blocks x
    let a1 ← Slice.index_usize streams «at»
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) x1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) v { «end» := count }
    let s1 ← draw.large.mend long1 a1 first s
    let v1 := index_mut_back s1
    let z := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) v2 { «end» := count }
    let i ← Slice.index_usize weights «at»
    let sums1 ← draw.large.add sums s2 i
    let i1 ← «at» + 1#usize
    let i2 ← draw.large.SPAN
    let b ← core.num.Usize.is_multiple_of i1 i2
    if b
    then
      let (s3, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U128) sums1
          { «end» := count }
      let s4 ← draw.large.shorten s3
      let sums2 := index_mut_back1 s4
      ok (cont (iter1, reader1, z, sums2))
    else ok (cont (iter1, reader1, z, sums1))

/-- [seed_engine::draw::large::run]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.run_loop
  (iter : core.ops.range.Range Std.Usize) (long1 : keys.Long)
  (first : Std.Usize) (blocks : Std.Usize) (reader : long.Reader)
  (x : draw.large.Strings) (sums : Slice Std.U128)
  (streams : Slice (Array Std.U8 64#usize)) (weights : Slice Std.U64)
  (count : Std.Usize) :
  Result (long.Reader × draw.large.Strings × (Slice Std.U128))
  := do
  loop
    (fun (iter1, reader1, x1, sums1) => draw.large.run_loop.body long1 first
      blocks streams weights count iter1 reader1 x1 sums1)
    (iter, reader, x, sums)

/-- [seed_engine::draw::large::run]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.run
  (long1 : keys.Long) (p : ((Slice (Array Std.U8 64#usize)) × (Slice Std.U64)))
  (p1 : (Std.Usize × Std.Usize)) (reader : long.Reader)
  (x : draw.large.Strings) (sums : Slice Std.U128) :
  Result (long.Reader × draw.large.Strings × (Slice Std.U128))
  := do
  let (streams, weights) := p
  let (first, blocks) := p1
  let count ← 2#usize * blocks
  let sums1 ← core.slice.Slice.fill core.clone.CloneU128 sums 0#u128
  let i := Slice.len streams
  let (reader1, x1, sums2) ←
    draw.large.run_loop { start := 0#usize, «end» := i } long1 first blocks
      reader x sums1 streams weights count
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) v { «end» := count }
  let s1 ← draw.large.reduce s sums2
  let v1 := index_mut_back s1
  let z := deref_mut_back v1
  ok (reader1, z, sums2)

/-- [seed_engine::draw::large::put]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.put
  (plan : program.Plan) (p : draw.Part Std.U64) (store1 : store.Store) :
  Result store.Store
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes p.wire
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Large6
  if b
  then
    let s := alloc.vec.Vec.deref p.points
    let v ← large.elements s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) p.points
    let v1 := index_mut_back (store.Data.Large v)
    ok { store1 with points := v1 }
  else
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    let v := index_mut_back (store.Data.Wide p.points)
    ok { store1 with points := v }

/-- [seed_engine::draw::spread]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.spread_loop0_loop0.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (run1 : Slice T)
  (room : Std.Usize) («from» : Std.Usize) (first : Std.Usize) (i : Std.Usize)
  (first1 : Std.Usize) («end» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i1 ← c * room
    let i2 ← i1 + first1
    let i3 ← i2 - «from»
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice T) run1 { start := i3 }
    let i4 ← «end» - first1
    let source ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := i4 }
    let i5 ← c * i
    let i6 ← i5 + first1
    let i7 ← i6 - first
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        T) v { start := i7 }
    let i8 ← «end» - first1
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice T) s1 { «end» := i8 }
    let s3 ← core.slice.Slice.copy_from_slice coremarkerCopyInst s2 source
    let s4 := index_mut_back1 s3
    let v1 := index_mut_back s4
    ok (cont (iter1, v1))

/-- [seed_engine::draw::spread]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.spread_loop0_loop0
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice T) (room : Std.Usize)
  («from» : Std.Usize) (first : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec T) (first1 : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, v1) => draw.spread_loop0_loop0.body coremarkerCopyInst run1
      room «from» first i first1 «end» iter1 v1)
    (iter, v)

/-- [seed_engine::draw::spread]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.spread_loop0.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (run1 : Slice T)
  (planes : Std.Usize) (room : Std.Usize) («from» : Std.Usize)
  (count : Std.Usize) (parts : Slice (draw.Part T)) (next : Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow ((Slice (draw.Part T)) × Std.Usize × Std.Usize)
    (Std.Usize × (Slice (draw.Part T))))
  := do
  let i1 := Slice.len parts
  if i < i1
  then
    let p ← Slice.index_usize parts i
    let i2 ← «from» + count
    if p.at < i2
    then
      let (part, index_mut_back) ← Slice.index_mut_usize parts i
      let first ← if part.at > «from»
                  then ok part.at
                  else ok «from»
      let i3 ← part.at + part.len
      let i4 ← «from» + count
      let «end» ← if i3 < i4
                  then part.at + part.len
                  else «from» + count
      let v ←
        draw.spread_loop0_loop0 coremarkerCopyInst
          { start := 0#usize, «end» := planes } run1 room «from» part.at
          part.len part.points first «end»
      let b ← alloc.vec.Vec.is_empty Global part.values
      let v1 ←
        if b
        then ok part.values
        else
          do
          let i5 ← planes * room
          let i6 ← i5 + first
          let i7 ← i6 - «from»
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice T) run1
              { start := i7 }
          let i8 ← «end» - first
          let source ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice T) s
              { «end» := i8 }
          let i9 ← first - part.at
          let i10 ← «end» - part.at
          let (s1, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
              T) part.values { start := i9, «end» := i10 }
          let s2 ←
            core.slice.Slice.copy_from_slice coremarkerCopyInst s1 source
          ok (index_mut_back1 s2)
      let i5 ← i + 1#usize
      let i6 ← part.at + part.len
      if «end» = i6
      then
        let s := index_mut_back { part with points := v, values := v1 }
        ok (cont (s, i5, i5))
      else
        let s := index_mut_back { part with points := v, values := v1 }
        ok (cont (s, next, i5))
    else ok (done (next, parts))
  else ok (done (next, parts))

/-- [seed_engine::draw::spread]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.spread_loop0
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (parts : Slice (draw.Part T)) (next : Std.Usize) (run1 : Slice T)
  (planes : Std.Usize) (room : Std.Usize) («from» : Std.Usize)
  (count : Std.Usize) (i : Std.Usize) :
  Result (Std.Usize × (Slice (draw.Part T)))
  := do
  loop
    (fun (parts1, next1, i1) => draw.spread_loop0.body coremarkerCopyInst run1
      planes room «from» count parts1 next1 i1)
    (parts, next, i)

/-- [seed_engine::draw::spread]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.spread
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (parts : Slice (draw.Part T)) (next : Std.Usize) (run1 : Slice T)
  (p : (Std.Usize × Std.Usize)) («from» : Std.Usize) (count : Std.Usize) :
  Result (Std.Usize × (Slice (draw.Part T)))
  := do
  let (planes, room) := p
  draw.spread_loop0 coremarkerCopyInst parts next run1 planes room «from» count
    next

/-- [seed_engine::draw::parts]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.parts_loop.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (plan : program.Plan) (wires : Slice Std.Usize)
  (second : Bool) (planes : Std.Usize) (own : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (draw.Part T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (draw.Part T))) (alloc.vec.Vec (draw.Part T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let wire1 ← Slice.index_usize wires i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes wire1
    match n.op with
    | program.Op.Drawn _ «at» =>
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) plan.nodes wire1
      let b : Bool ←
        match n1.op with
        | program.Op.Drawn _ _ => ok false
        | program.Op.Second _ _ => ok true
        | program.Op.Low _ => ok false
        | program.Op.Sum _ _ => ok false
        | program.Op.Given => ok false
        | program.Op.OfSet _ => ok false
        | program.Op.Shown => ok false
        | program.Op.Xor _ _ => ok false
        | program.Op.Not _ => ok false
        | program.Op.And _ _ => ok false
        | program.Op.Flip _ _ => ok false
        | program.Op.Concat _ => ok false
        | program.Op.Pick _ _ => ok false
        | program.Op.Zero => ok false
      if b = second
      then
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) plan.nodes wire1
        let n3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) plan.nodes wire1
        let len ←
          match n3.ring with
          | program.Ring.Bit => core.num.Usize.div_ceil n2.count 64#usize
          | program.Ring.Residue => ok n2.count
          | program.Ring.K => 4#usize * n2.count
          | program.Ring.F => fq.DEGREE * n2.count
          | program.Ring.Z _ => ok n2.count
          | program.Ring.L _ => 256#usize * n2.count
          | program.Ring.P => ok n2.count
          | program.Ring.Six => 6#usize * n2.count
          | program.Ring.Short => ok n2.count
          | program.Ring.P26 => fp.DEGREE * n2.count
          | program.Ring.Large => ok n2.count
          | program.Ring.Large6 => 6#usize * n2.count
        let t ← coredefaultDefaultInst.default
        let i1 ← planes * len
        let points ← alloc.vec.from_elem coremarkerCopyInst.cloneInst t i1
        let t1 ← coredefaultDefaultInst.default
        let i2 ← lift (UScalar.cast_fromBool .Usize own)
        let i3 ← i2 * len
        let values ← alloc.vec.from_elem coremarkerCopyInst.cloneInst t1 i3
        let out1 ←
          alloc.vec.Vec.push out ({ wire := wire1, «at», len, points, values }
            : draw.Part T)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    | program.Op.Second _ «at» =>
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) plan.nodes wire1
      let b : Bool ←
        match n1.op with
        | program.Op.Drawn _ _ => ok false
        | program.Op.Second _ _ => ok true
        | program.Op.Low _ => ok false
        | program.Op.Sum _ _ => ok false
        | program.Op.Given => ok false
        | program.Op.OfSet _ => ok false
        | program.Op.Shown => ok false
        | program.Op.Xor _ _ => ok false
        | program.Op.Not _ => ok false
        | program.Op.And _ _ => ok false
        | program.Op.Flip _ _ => ok false
        | program.Op.Concat _ => ok false
        | program.Op.Pick _ _ => ok false
        | program.Op.Zero => ok false
      if b = second
      then
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) plan.nodes wire1
        let n3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) plan.nodes wire1
        let len ←
          match n3.ring with
          | program.Ring.Bit => core.num.Usize.div_ceil n2.count 64#usize
          | program.Ring.Residue => ok n2.count
          | program.Ring.K => 4#usize * n2.count
          | program.Ring.F => fq.DEGREE * n2.count
          | program.Ring.Z _ => ok n2.count
          | program.Ring.L _ => 256#usize * n2.count
          | program.Ring.P => ok n2.count
          | program.Ring.Six => 6#usize * n2.count
          | program.Ring.Short => ok n2.count
          | program.Ring.P26 => fp.DEGREE * n2.count
          | program.Ring.Large => ok n2.count
          | program.Ring.Large6 => 6#usize * n2.count
        let t ← coredefaultDefaultInst.default
        let i1 ← planes * len
        let points ← alloc.vec.from_elem coremarkerCopyInst.cloneInst t i1
        let t1 ← coredefaultDefaultInst.default
        let i2 ← lift (UScalar.cast_fromBool .Usize own)
        let i3 ← i2 * len
        let values ← alloc.vec.from_elem coremarkerCopyInst.cloneInst t1 i3
        let out1 ←
          alloc.vec.Vec.push out ({ wire := wire1, «at», len, points, values }
            : draw.Part T)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    | program.Op.Low _ => ok (cont (iter1, out))
    | program.Op.Sum _ _ => ok (cont (iter1, out))
    | program.Op.Given => ok (cont (iter1, out))
    | program.Op.OfSet _ => ok (cont (iter1, out))
    | program.Op.Shown => ok (cont (iter1, out))
    | program.Op.Xor _ _ => ok (cont (iter1, out))
    | program.Op.Not _ => ok (cont (iter1, out))
    | program.Op.And _ _ => ok (cont (iter1, out))
    | program.Op.Flip _ _ => ok (cont (iter1, out))
    | program.Op.Concat _ => ok (cont (iter1, out))
    | program.Op.Pick _ _ => ok (cont (iter1, out))
    | program.Op.Zero => ok (cont (iter1, out))

/-- [seed_engine::draw::parts]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.parts_loop
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (wires : Slice Std.Usize) (second : Bool)
  (planes : Std.Usize) (own : Bool) (out : alloc.vec.Vec (draw.Part T)) :
  Result (alloc.vec.Vec (draw.Part T))
  := do
  loop
    (fun (iter1, out1) => draw.parts_loop.body coremarkerCopyInst
      coredefaultDefaultInst plan wires second planes own iter1 out1)
    (iter, out)

/-- [seed_engine::draw::parts]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.parts
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (plan : program.Plan) (wires : Slice Std.Usize)
  (second : Bool) (planes : Std.Usize) (own : Bool) :
  Result (alloc.vec.Vec (draw.Part T))
  := do
  let i := Slice.len wires
  draw.parts_loop coremarkerCopyInst coredefaultDefaultInst
    { start := 0#usize, «end» := i } plan wires second planes own
    (alloc.vec.Vec.new (draw.Part T))

/-- [seed_engine::draw::run_end]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.run_end
  (chunk : Std.Usize) (region : program.Region) («from» : Std.Usize)
  (blocks : Std.Usize) :
  Result Std.Usize
  := do
  let i ← «from» + chunk
  let i1 ← region.start + «from»
  let i2 ← i1 % chunk
  let «end» ← i - i2
  if «end» < blocks
  then ok «end»
  else ok blocks

/-- [seed_engine::draw::large::draw]: loop body 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.draw_loop0.body
  (keys1 : keys.Keys) (streams : Slice (Array Std.U8 64#usize))
  (u : program.Use) (f : program.Family) (u1 : program.Unit) (i : Std.Usize)
  (i1 : Std.U32) (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize)
  (b : Bool) (i2 : Std.Usize) (i3 : Std.Usize)
  (weights : alloc.vec.Vec Std.U64) (chunk : Std.Usize) (blocks : Std.Usize)
  (room : Std.Usize) (reader : long.Reader) («from» : Std.Usize)
  (next : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (all : alloc.vec.Vec (draw.Part Std.U64)) :
  Result (ControlFlow (long.Reader × Std.Usize × Std.Usize × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U128)) ×
    (alloc.vec.Vec (draw.Part Std.U64))) (long.Reader × (alloc.vec.Vec
    (draw.Part Std.U64))))
  := do
  if «from» < blocks
  then
    let «to» ←
      draw.run_end chunk
        {
          stream := u,
          family := f,
          unit := u1,
          slot := i,
          also := i1,
          «name» := p,
          copy := o,
          apart := b,
          len := i2,
          start := i3
        } «from» blocks
    let i4 ← i3 + «from»
    let i5 ← «to» - «from»
    let s := alloc.vec.Vec.deref weights
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) sums
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (reader1, x, s2) ←
      draw.large.run keys1.terms.long (streams, s) (i4, i5) reader z s1
    let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut all)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) x
    let s4 := alloc.vec.Vec.deref v1
    let i6 ← 2#usize * «from»
    let i7 ← «to» - «from»
    let i8 ← 2#usize * i7
    let (next1, s5) ←
      draw.spread core.marker.CopyU64 s3 next s4 (1#usize, room) i6 i8
    let all1 := deref_mut_back2 s5
    let v2 := deref_mut_back1 s2
    let sums1 := deref_mut_back v2
    ok (cont (reader1, «to», next1, x, sums1, all1))
  else ok (done (reader, all))

/-- [seed_engine::draw::large::draw]: loop 0:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.draw_loop0
  (keys1 : keys.Keys) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (u : program.Use) (f : program.Family)
  (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (i2 : Std.Usize) (i3 : Std.Usize) (weights : alloc.vec.Vec Std.U64)
  (chunk : Std.Usize) (blocks : Std.Usize) («from» : Std.Usize)
  (next : Std.Usize) (room : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (all : alloc.vec.Vec (draw.Part Std.U64)) :
  Result (long.Reader × (alloc.vec.Vec (draw.Part Std.U64)))
  := do
  loop
    (fun (reader1, from1, next1, z1, sums1, all1) => draw.large.draw_loop0.body
      keys1 streams u f u1 i i1 p o b i2 i3 weights chunk blocks room reader1
      from1 next1 z1 sums1 all1)
    (reader, «from», next, z, sums, all)

/-- [seed_engine::draw::large::draw]: loop body 1:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.large.draw_loop1.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (all : alloc.vec.Vec (draw.Part Std.U64)) (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (draw.Part Std.U64)) × store.Store)
    store.Store)
  := do
  let (o3, all1) ← alloc.vec.Vec.pop Global all
  match o3 with
  | none => ok (done store1)
  | some p1 =>
    let store2 ←
      draw.large.put
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } p1 store1
    ok (cont (all1, store2))

/-- [seed_engine::draw::large::draw]: loop 1:
    Source: 'seed-engine/src/draw/large.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.large.draw_loop1
  (all : alloc.vec.Vec (draw.Part Std.U64)) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (store1 : store.Store) :
  Result store.Store
  := do
  loop
    (fun (all1, store2) => draw.large.draw_loop1.body t p v v1 v2 v3 v4 v5 v6
      v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 all1 store2)
    (all, store1)

/-- [seed_engine::draw::large::draw]:
    Source: 'seed-engine/src/draw/large.rs' -/
def _root_.seed_engine.draw.large.draw
  (keys1 : keys.Keys) (plan : program.Plan)
  (p : (Std.Usize × (Slice Std.Usize)))
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (store1 : store.Store) :
  Result (long.Reader × store.Store)
  := do
  let (r, wires) := p
  let region ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      plan.regions r
  let weights ← draw.large.weights keys1
  let chunk ← long.Reader.chunk reader true
  let blocks ← core.num.Usize.div_ceil region.len 2#usize
  let blocks1 ← if blocks < chunk
                then ok blocks
                else ok chunk
  let room ← 2#usize * blocks1
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 room
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 room
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)) v1
  let all ←
    draw.parts core.marker.CopyU64 core.default.DefaultU64 plan wires false
      1#usize false
  let (reader1, all1) ←
    draw.large.draw_loop0 keys1 streams reader region.stream region.family
      region.unit region.slot region.also region.name region.copy region.apart
      region.len region.start weights chunk blocks 0#usize 0#usize room z sums
      all
  let store2 ←
    draw.large.draw_loop1 all1 plan.terms plan.parties plan.nodes plan.steps
      plan.publics plan.lines plan.regions plan.ties plan.numbers plan.factors
      plan.factors_ready plan.own_wires plan.link plan.weighed plan.folds
      plan.run plan.checks plan.covered plan.rounds plan.firm plan.seals store1
  ok (reader1, store2)

/-- [seed_engine::draw::numbers::SPAN]
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.numbers.SPAN : Result Std.Usize := 1#usize <<< 14#i32

/-- [seed_engine::draw::numbers::table_ring]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.table_ring_loop.body
  (e : small.Small) (factors : Slice (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) out i1
    let i2 ← core.num.Usize.trailing_zeros set
    let i3 ← lift (UScalar.cast .Usize i2)
    let a1 ← Slice.index_usize factors i3
    let a2 ← gr.mul e a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 8#usize)) out set
    let out1 := index_mut_back a2
    ok (cont (iter1, out1))

/-- [seed_engine::draw::numbers::table_ring]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.table_ring_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (factors : Slice (Array Std.U64 8#usize))
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => draw.numbers.table_ring_loop.body e factors iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::numbers::table_ring]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.table_ring
  (e : small.Small) (factors : Slice (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let i := Slice.len factors
  let i1 ← 1#usize <<< i
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64)
      gr.ONE i1
  let i2 := alloc.vec.Vec.len out
  draw.numbers.table_ring_loop { start := 1#usize, «end» := i2 } e factors out

/-- [seed_engine::draw::numbers::table_p]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.table_p_loop.body
  (factors : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out
        i1
    let i3 ← core.num.Usize.trailing_zeros set
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← Slice.index_usize factors i4
    let i6 ← prime.mul i2 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out set
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [seed_engine::draw::numbers::table_p]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.table_p_loop
  (iter : core.ops.range.Range Std.Usize) (factors : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.table_p_loop.body factors iter1 out1)
    (iter, out)

/-- [seed_engine::draw::numbers::table_p]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.table_p
  (factors : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len factors
  let i1 ← 1#usize <<< i
  let out ← alloc.vec.from_elem core.clone.CloneU64 1#u64 i1
  let i2 := alloc.vec.Vec.len out
  draw.numbers.table_p_loop { start := 1#usize, «end» := i2 } factors out

/-- [seed_engine::draw::numbers::times]: loop body 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.times_loop0_loop0.body
  (columns : Array (Array Std.U64 8#usize) 8#usize) (x : Array Std.U64 8#usize)
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize out c
    let a ← Array.index_usize columns d
    let i1 ← Array.index_usize a c
    let i2 ← Array.index_usize x d
    let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U64.wrapping_add i i3)
    let a1 ← Array.update out c i4
    ok (cont (iter1, a1))

/-- [seed_engine::draw::numbers::times]: loop 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : Array (Array Std.U64 8#usize) 8#usize) (x : Array Std.U64 8#usize)
  (out : Array Std.U64 8#usize) (d : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.times_loop0_loop0.body columns x d iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::numbers::times]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.times_loop0.body
  (columns : Array (Array Std.U64 8#usize) 8#usize) (x : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let out1 ←
      draw.numbers.times_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        columns x out d
    ok (cont (iter1, out1))

/-- [seed_engine::draw::numbers::times]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.times_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : Array (Array Std.U64 8#usize) 8#usize) (x : Array Std.U64 8#usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.times_loop0.body columns x iter1 out1)
    (iter, out)

/-- [seed_engine::draw::numbers::times]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.times
  (columns : Array (Array Std.U64 8#usize) 8#usize) (x : Array Std.U64 8#usize)
  :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  draw.numbers.times_loop0 { start := 0#usize, «end» := 8#usize } columns x out

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::new]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Weights.new_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (slot : Std.Usize) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some u =>
    let i4 ← 1#u32 <<< u
    let i5 ← lift (UScalar.cast .U8 i3)
    let i6 ← i5 + 1#u8
    let i7 ←
      keys.Terms.slot { n := i, f := i1, holders := a, long := l, slots := i2 }
        slot
    let a1 ← gr.phi e i4 i6 i7
    let factors1 ← alloc.vec.Vec.push factors a1
    ok (cont (iter1, factors1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::new]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Weights.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (slot : Std.Usize) (e : small.Small)
  (factors : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, factors1) => draw.numbers.Weights.new_loop.body i i1 a l i2 i3
      slot e iter1 factors1)
    (iter, factors)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::new]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Weights.new
  (keys1 : keys.Keys) (slot : Std.Usize) : Result draw.numbers.Weights := do
  let e ← keys.Terms.small keys1.terms
  let half ← keys1.terms.n / 2#usize
  let factors ←
    draw.numbers.Weights.new_loop { start := 0#usize, «end» := keys1.terms.n }
      keys1.terms.n keys1.terms.f keys1.terms.holders keys1.terms.long
      keys1.terms.slots keys1.me slot e (alloc.vec.Vec.new (Array Std.U64
      8#usize))
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U64 8#usize)) factors { «end» := half }
  let low ← draw.numbers.table_ring e s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Array
      Std.U64 8#usize)) factors { start := half }
  let high ← draw.numbers.table_ring e s1
  let i ← keys1.terms.n + keys1.terms.slots
  let points ← i - 1#usize
  let a ← gr.columns e gr.ONE
  ok { points, half, low, high, last := 0#usize, columns := a }

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::turn]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Weights.turn
  (self : draw.numbers.Weights) (high : Std.Usize) :
  Result draw.numbers.Weights
  := do
  if high != self.last
  then
    let s ← small.Small.of self.points
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) self.high high
    let a1 ← gr.columns s a
    ok { self with last := high, columns := a1 }
  else ok self

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::of]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Weights.of
  (self : draw.numbers.Weights) (set : Std.U32) :
  Result ((Array Std.U64 8#usize) × draw.numbers.Weights)
  := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← i >>> self.half
  let self1 ← draw.numbers.Weights.turn self i1
  let i2 ← lift (UScalar.cast .Usize set)
  let i3 ← 1#usize <<< self1.half
  let i4 ← i3 - 1#usize
  let i5 ← lift (i2 &&& i4)
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      8#usize)) self1.low i5
  let a1 ← draw.numbers.times self1.columns a
  ok (a1, self1)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::group]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Weights.group_loop.body
  (sets : Slice Std.U32) (held : Slice Std.Usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : draw.numbers.Weights)
  (out : Array (Array Std.U64 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.numbers.Weights
    × (Array (Array Std.U64 8#usize) 8#usize)) ((Array (Array Std.U64 8#usize)
    8#usize) × draw.numbers.Weights))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some g =>
    let i ← first + g
    let i1 ← Slice.index_usize held i
    let i2 ← Slice.index_usize sets i1
    let (a, self1) ← draw.numbers.Weights.of self i2
    let a1 ← Array.update out g a
    ok (cont (iter1, self1, a1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::group]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Weights.group_loop
  (iter : core.ops.range.Range Std.Usize) (self : draw.numbers.Weights)
  (sets : Slice Std.U32) (held : Slice Std.Usize) (first : Std.Usize)
  (out : Array (Array Std.U64 8#usize) 8#usize) :
  Result ((Array (Array Std.U64 8#usize) 8#usize) × draw.numbers.Weights)
  := do
  loop
    (fun (iter1, self1, out1) => draw.numbers.Weights.group_loop.body sets held
      first iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Weights}::group]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Weights.group
  (self : draw.numbers.Weights) (sets : Slice Std.U32) (held : Slice Std.Usize)
  (first : Std.Usize) :
  Result ((Array (Array Std.U64 8#usize) 8#usize) × draw.numbers.Weights)
  := do
  let a := Array.repeat 8#usize 0#u64
  let out := Array.repeat 8#usize a
  let i := Slice.len held
  let i1 ← i - first
  let i2 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize draw.kernels.GROUP i1
  draw.numbers.Weights.group_loop { start := 0#usize, «end» := i2 } self sets
    held first out

/-- [seed_engine::draw::short::table_q]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.table_q_loop.body
  (factors : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
        i1
    let i3 ← core.num.Usize.trailing_zeros set
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← Slice.index_usize factors i4
    let i6 ← mldsa.ring.mul i2 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out set
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [seed_engine::draw::short::table_q]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.table_q_loop
  (iter : core.ops.range.Range Std.Usize) (factors : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => draw.short.table_q_loop.body factors iter1 out1)
    (iter, out)

/-- [seed_engine::draw::short::table_q]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.table_q
  (factors : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len factors
  let i1 ← 1#usize <<< i
  let out ← alloc.vec.from_elem core.clone.CloneU32 1#u32 i1
  let i2 := alloc.vec.Vec.len out
  draw.short.table_q_loop { start := 1#usize, «end» := i2 } factors out

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::new]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Primes.new_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec Std.U64) (over_q : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (factors, over_q))
  | some u =>
    let i1 ← 1#u32 <<< u
    let i2 ← prime.phi i1 i
    let factors1 ← alloc.vec.Vec.push factors i2
    let i3 ← 1#u32 <<< u
    let i4 ← fq.phi_at i3 i 0#usize
    let over_q1 ← alloc.vec.Vec.push over_q i4
    ok (cont (iter1, factors1, over_q1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::new]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Primes.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (factors : alloc.vec.Vec Std.U64) (over_q : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, factors1, over_q1) => draw.numbers.Primes.new_loop.body i
      iter1 factors1 over_q1)
    (iter, factors, over_q)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::new]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Primes.new
  (keys1 : keys.Keys) : Result draw.numbers.Primes := do
  let half ← keys1.terms.n / 2#usize
  let (factors, over_q) ←
    draw.numbers.Primes.new_loop { start := 0#usize, «end» := keys1.terms.n }
      keys1.me (alloc.vec.Vec.new Std.U64) (alloc.vec.Vec.new Std.U32)
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      over_q { «end» := half }
  let v ← draw.short.table_q s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) over_q { start := half }
  let v1 ← draw.short.table_q s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)
      factors { «end» := half }
  let v2 ← draw.numbers.table_p s2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) factors { start := half }
  let v3 ← draw.numbers.table_p s3
  ok
    { half, low := v2, high := v3, residues := (Array.make 2#usize [ v, v1 ]) }

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::of]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Primes.of
  (self : draw.numbers.Primes) (set : Std.U32) : Result Std.U64 := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let i3 ← lift (i &&& i2)
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.low i3
  let i5 ← lift (UScalar.cast .Usize set)
  let i6 ← i5 >>> self.half
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.high i6
  prime.mul i4 i7

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::all]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Primes.all_loop.body
  (self : draw.numbers.Primes) (sets : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize sets i
    let i2 ← draw.numbers.Primes.of self i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::all]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Primes.all_loop
  (iter : core.ops.range.Range Std.Usize) (self : draw.numbers.Primes)
  (sets : Slice Std.U32) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.Primes.all_loop.body self sets iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::all]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Primes.all
  (self : draw.numbers.Primes) (sets : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len sets
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len sets
  draw.numbers.Primes.all_loop { start := 0#usize, «end» := i1 } self sets out

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Primes}::residue]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Primes.residue
  (self : draw.numbers.Primes) (set : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let low ← lift (i &&& i2)
  let i3 ← lift (UScalar.cast .Usize set)
  let high ← i3 >>> self.half
  let v ← Array.index_usize self.residues 0#usize
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v low
  let v1 ← Array.index_usize self.residues 1#usize
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 high
  mldsa.ring.mul i4 i5

/-- [seed_engine::draw::numbers::twos]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.twos_loop.body
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize bytes i4
    let i6 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i2, i5 ]))
    let i7 ← lift (UScalar.cast .U64 i6)
    let t ← kernelsNumberInst.cut i7
    let s ← Slice.update «to» i t
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::twos]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.twos_loop
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice T)
  (bytes : Slice Std.U8) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, to1) => draw.numbers.twos_loop.body kernelsNumberInst bytes
      iter1 to1)
    (iter, «to»)

/-- [seed_engine::draw::numbers::twos]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.twos
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) («to» : Slice T)
  (bytes : Slice Std.U8) :
  Result (Slice T)
  := do
  let i := Slice.len «to»
  draw.numbers.twos_loop kernelsNumberInst { start := 0#usize, «end» := i }
    «to» bytes

/-- [seed_engine::draw::numbers::fours]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.fours_loop.body
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← 4#usize * i
    let i2 ← 4#usize * i
    let i3 ← i2 + 4#usize
    let b ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize b 0#usize
    let i5 ← Slice.index_usize b 1#usize
    let i6 ← Slice.index_usize b 2#usize
    let i7 ← Slice.index_usize b 3#usize
    let i8 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i4, i5, i6, i7 ]))
    let i9 ← lift (UScalar.cast .U64 i8)
    let t ← kernelsNumberInst.cut i9
    let s ← Slice.update «to» i t
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::fours]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.fours_loop
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice T)
  (bytes : Slice Std.U8) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, to1) => draw.numbers.fours_loop.body kernelsNumberInst bytes
      iter1 to1)
    (iter, «to»)

/-- [seed_engine::draw::numbers::fours]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.fours
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) («to» : Slice T)
  (bytes : Slice Std.U8) :
  Result (Slice T)
  := do
  let i := Slice.len «to»
  draw.numbers.fours_loop kernelsNumberInst { start := 0#usize, «end» := i }
    «to» bytes

/-- [seed_engine::draw::numbers::eights]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.eights_loop.body
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← lanes.word bytes i
    let t ← kernelsNumberInst.cut i1
    let s ← Slice.update «to» i t
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::eights]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.eights_loop
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice T)
  (bytes : Slice Std.U8) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, to1) => draw.numbers.eights_loop.body kernelsNumberInst bytes
      iter1 to1)
    (iter, «to»)

/-- [seed_engine::draw::numbers::eights]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.eights
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) («to» : Slice T)
  (bytes : Slice Std.U8) :
  Result (Slice T)
  := do
  let i := Slice.len «to»
  draw.numbers.eights_loop kernelsNumberInst { start := 0#usize, «end» := i }
    «to» bytes

/-- [seed_engine::draw::numbers::unpack]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.unpack
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) («to» : Slice T)
  (bytes : Slice Std.U8) (size : Std.Usize) :
  Result (Slice T)
  := do
  if size = 2#usize
  then draw.numbers.twos kernelsNumberInst «to» bytes
  else
    if size = 4#usize
    then draw.numbers.fours kernelsNumberInst «to» bytes
    else draw.numbers.eights kernelsNumberInst «to» bytes

/-- [seed_engine::draw::numbers::{impl seed_engine::ext::Sink for seed_engine::draw::numbers::Rows<T>}::take]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Rows.Insts.Seed_engineExtSink.take
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (self : draw.numbers.Rows T) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result (draw.numbers.Rows T)
  := do
  let i ← 16#usize / self.size
  let i1 ← i * «at»
  let «from» ← self.first + i1
  let i2 := Slice.len bytes
  let len ← i2 / self.size
  let i3 ← «from» + len
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T)
      self.all { start := «from», «end» := i3 }
  let s1 ← draw.numbers.unpack kernelsNumberInst s bytes self.size
  let v := index_mut_back s1
  ok { self with all := v }

/-- Trait implementation: [seed_engine::draw::numbers::{impl seed_engine::ext::Sink for seed_engine::draw::numbers::Rows<T>}]
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[reducible]
def _root_.seed_engine.draw.numbers.Rows.Insts.Seed_engineExtSink {T : Type} (kernelsNumberInst :
  draw.kernels.Number T) : ext.Sink (draw.numbers.Rows T) := {
  take := draw.numbers.Rows.Insts.Seed_engineExtSink.take kernelsNumberInst
}

/-- [seed_engine::draw::numbers::reduce]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.reduce (x : Std.U128) : Result Std.U64 := do
  let i ← x >>> 60#i32
  let i1 ← prime.reduce i
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i2 <<< 60#i32
  let i4 ← 1#u128 <<< 60#i32
  let i5 ← i4 - 1#u128
  let i6 ← lift (x &&& i5)
  let i7 ← lift (i3 ||| i6)
  prime.reduce i7

/-- [seed_engine::draw::numbers::narrow_chunk]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.narrow_chunk
  (reader : long.Reader) (slots : Std.Usize) : Result Std.Usize := do
  let i ← long.Reader.chunk reader true
  let i1 ← if slots > 1#usize
           then ok 2#usize
           else ok 1#usize
  i / i1

/-- [seed_engine::draw::numbers::wide_chunk]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.wide_chunk
  (reader : long.Reader) (size : Std.Usize) (slots : Std.Usize) :
  Result Std.Usize
  := do
  let i ← long.Reader.chunk reader true
  let i1 ← i * size
  let i2 ← if slots > 1#usize
           then ok 32#usize
           else ok 16#usize
  i1 / i2

/-- [seed_engine::draw::numbers::{impl core::ops::drop::Drop for seed_engine::draw::numbers::Narrow<T>}::drop]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Narrow.Insts.CoreOpsDropDrop.drop
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (self : draw.numbers.Narrow T) :
  Result (draw.numbers.Narrow T)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      kernelsNumberInst.zeroizeDefaultIsZeroesInst) self.x.all
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      kernelsNumberInst.zeroizeDefaultIsZeroesInst) self.sums
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.halves
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.both
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.low
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.run
  ok
    {
      self
        with
        x := { self.x with all := v },
        sums := v1,
        halves := v2,
        both := v3,
        low := v4,
        run := v5
    }

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::new]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Narrow.new
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) (unit : program.Unit)
  (slots : Std.Usize) (m : Std.Usize) (room : Std.Usize) :
  Result (draw.numbers.Narrow T)
  := do
  let b ← program.Unit.Insts.CoreCmpPartialEqUnit.eq unit program.Unit.Up
  let up ← lift (UScalar.cast_fromBool .Usize b)
  let b1 ← program.Unit.Insts.CoreCmpPartialEqUnit.eq unit program.Unit.Small
  let small1 ← lift (UScalar.cast_fromBool .Usize b1)
  let t ←
    kernelsNumberInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← draw.kernels.GROUP * room
  let v ←
    alloc.vec.from_elem
      kernelsNumberInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
      t i
  let i1 ← program.Unit.bytes unit 1#usize
  let t1 ←
    kernelsNumberInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i2 ← slots * m
  let i3 ← i2 * room
  let v1 ←
    alloc.vec.from_elem
      kernelsNumberInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
      t1 i3
  let i4 ← up * 2#usize
  let i5 ← i4 * room
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
  let i6 ← small1 * 2#usize
  let i7 ← i6 * room
  let v3 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i7
  let i8 ← small1 * room
  let v4 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i8
  let i9 ← m * room
  let v5 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i9
  ok
    {
      unit,
      room,
      x := { all := v, first := 0#usize, size := i1 },
      sums := v1,
      halves := v2,
      both := v3,
      low := v4,
      run := v5
    }

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::clear]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Narrow.clear
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (self : draw.numbers.Narrow T) :
  Result (draw.numbers.Narrow T)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sums)
  let t ←
    kernelsNumberInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let s1 ←
    core.slice.Slice.fill
      kernelsNumberInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
      s t
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.halves)
  let s3 ← core.slice.Slice.fill core.clone.CloneU64 s2 0#u64
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self.both)
  let s5 ← core.slice.Slice.fill core.clone.CloneU128 s4 0#u128
  let v := deref_mut_back s1
  let v1 := deref_mut_back1 s3
  let v2 := deref_mut_back2 s5
  ok { self with sums := v, halves := v1, both := v2 }

/-- [seed_engine::draw::numbers::add_small]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.add_small_loop.body
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) (x : Slice T)
  (over_p : Std.U64) (over_q : Std.U32) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (both : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some i =>
    let t ← Slice.index_usize x i
    let i1 ← kernelsNumberInst.wide t
    let i2 ← gr.mask 26#usize
    let r ← lift (i1 &&& i2)
    let i3 ← Slice.index_usize both i
    let i4 ← lift (UScalar.cast .U128 r)
    let i5 ← lift (UScalar.cast .U128 over_p)
    let i6 ← lift (core.num.U128.wrapping_mul i4 i5)
    let i7 ← lift (core.num.U128.wrapping_add i3 i6)
    let both1 ← Slice.update both i i7
    let i8 ← room + i
    let i9 ← Slice.index_usize both1 i8
    let i10 ← lift (UScalar.cast .U64 over_q)
    let i11 ← lift (core.num.U64.wrapping_mul r i10)
    let i12 ← lift (UScalar.cast .U128 i11)
    let i13 ← lift (core.num.U128.wrapping_add i9 i12)
    let i14 ← room + i
    let s ← Slice.update both1 i14 i13
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::add_small]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.add_small_loop
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (iter : core.ops.range.Range Std.Usize) (both : Slice Std.U128) (x : Slice T)
  (over_p : Std.U64) (over_q : Std.U32) (room : Std.Usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, both1) => draw.numbers.add_small_loop.body kernelsNumberInst x
      over_p over_q room iter1 both1)
    (iter, both)

/-- [seed_engine::draw::numbers::add_small]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.add_small
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (both : Slice Std.U128) (x : Slice T) (over_p : Std.U64) (over_q : Std.U32) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len both
  let room ← i / 2#usize
  let i1 := Slice.len x
  draw.numbers.add_small_loop kernelsNumberInst
    { start := 0#usize, «end» := i1 } both x over_p over_q room

/-- [seed_engine::draw::numbers::add_up]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.add_up_loop.body
  {T : Type} (kernelsNumberInst : draw.kernels.Number T) (x : Slice T)
  (a : Array Std.U64 2#usize) (b : Array Std.U64 2#usize)
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U64)
  (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let t ← Slice.index_usize x i
    let i1 ← kernelsNumberInst.wide t
    let i2 ← gr.mask 17#usize
    let r ← lift (i1 &&& i2)
    let i3 ← Array.index_usize a 0#usize
    let first ← lift (core.num.U64.wrapping_mul r i3)
    let i4 ← Array.index_usize a 1#usize
    let second ← lift (core.num.U64.wrapping_mul r i4)
    let i5 ← Slice.index_usize low i
    let i6 ← lift (core.num.U64.wrapping_add i5 first)
    let i7 ← r >>> 16#i32
    let i8 ← Array.index_usize b 0#usize
    let i9 ← lift (core.num.U64.wrapping_mul i7 i8)
    let i10 ← lift (core.num.U64.wrapping_add i6 i9)
    let s ← Slice.update low i i10
    let i11 ← Slice.index_usize high i
    let i12 ← lift (core.num.U64.wrapping_add i11 second)
    let i13 ← r >>> 16#i32
    let i14 ← Array.index_usize b 1#usize
    let i15 ← lift (core.num.U64.wrapping_mul i13 i14)
    let i16 ← lift (core.num.U64.wrapping_add i12 i15)
    let s1 ← Slice.update high i i16
    ok (cont (iter1, s, s1))

/-- [seed_engine::draw::numbers::add_up]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.add_up_loop
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) (low : Slice Std.U64)
  (high : Slice Std.U64) (a : Array Std.U64 2#usize)
  (b : Array Std.U64 2#usize) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => draw.numbers.add_up_loop.body
      kernelsNumberInst x a b iter1 low1 high1)
    (iter, low, high)

/-- [seed_engine::draw::numbers::add_up]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.add_up
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (halves : Slice Std.U64) (x : Slice T) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← prime.P
  let i1 ← i >>> 17#i32
  let scaled ← prime.mul weight i1
  let i2 := Slice.len halves
  let room ← i2 / 2#usize
  let ((low, high), split_at_mut_back) ←
    core.slice.Slice.split_at_mut halves room
  let i3 ← gr.mask 24#usize
  let i4 ← lift (scaled &&& i3)
  let i5 ← scaled >>> 24#i32
  let i6 ← gr.mask 24#usize
  let i7 ← lift (weight &&& i6)
  let i8 ← weight >>> 24#i32
  let i9 := Slice.len x
  let (low1, high1) ←
    draw.numbers.add_up_loop kernelsNumberInst
      { start := 0#usize, «end» := i9 } x low high
      (Array.make 2#usize [ i4, i5 ]) (Array.make 2#usize [ i7, i8 ])
  ok (split_at_mut_back (low1, high1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::second]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Narrow.second
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (self : draw.numbers.Narrow T) (count : Std.Usize)
  (primes : draw.numbers.Primes) (set : Std.U32) :
  Result (draw.numbers.Narrow T)
  := do
  let b ← program.Unit.Insts.CoreCmpPartialEqUnit.eq self.unit program.Unit.Up
  if b
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.halves)
    let i ← self.x.first + count
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T)
        self.x.all { start := self.x.first, «end» := i }
    let i1 ← draw.numbers.Primes.of primes set
    let s2 ← draw.numbers.add_up kernelsNumberInst s s1 i1
    let v := deref_mut_back s2
    ok { self with halves := v }
  else
    let b1 ←
      program.Unit.Insts.CoreCmpPartialEqUnit.eq self.unit program.Unit.Small
    if b1
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.both)
      let i ← self.x.first + count
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T)
          self.x.all { start := self.x.first, «end» := i }
      let i1 ← draw.numbers.Primes.of primes set
      let i2 ← draw.numbers.Primes.residue primes set
      let s2 ← draw.numbers.add_small kernelsNumberInst s s1 i1 i2
      let v := deref_mut_back s2
      ok { self with both := v }
    else ok self

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::read]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Narrow.read_loop.body
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (v : alloc.vec.Vec Std.Usize) (p : draw.numbers.Primes) (i : Std.Usize)
  (sets : Slice Std.U32) (streams : Slice (Array Std.U8 64#usize))
  (span : (Std.Usize × Std.Usize)) (iter : core.ops.range.Range Std.Usize)
  (self : draw.numbers.Narrow T) (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (draw.numbers.Narrow
    T) × long.Reader) ((draw.numbers.Narrow T) × long.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, reader))
  | some g =>
    let i1 ← i + g
    let «at» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i1
    let i2 ← g * self.room
    let a ← Slice.index_usize streams «at»
    let (i3, i4) := span
    let (reader1, r) ←
      long.Reader.pour (draw.numbers.Rows.Insts.Seed_engineExtSink
        kernelsNumberInst) reader a i3 i4 { self.x with first := i2 }
    let i5 ← 16#usize / r.size
    let i6 ← i5 * i4
    let i7 ← Slice.index_usize sets «at»
    let self1 ←
      draw.numbers.Narrow.second kernelsNumberInst { self with x := r } i6 p i7
    ok (cont (iter1, self1, reader1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::read]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Narrow.read_loop
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (iter : core.ops.range.Range Std.Usize) (self : draw.numbers.Narrow T)
  (v : alloc.vec.Vec Std.Usize) (p : draw.numbers.Primes) (i : Std.Usize)
  (sets : Slice Std.U32) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (span : (Std.Usize × Std.Usize)) :
  Result ((draw.numbers.Narrow T) × long.Reader)
  := do
  loop
    (fun (iter1, self1, reader1) => draw.numbers.Narrow.read_loop.body
      kernelsNumberInst v p i sets streams span iter1 self1 reader1)
    (iter, self, reader)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::read]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Narrow.read
  {T : Type} (kernelsNumberInst : draw.kernels.Number T)
  (self : draw.numbers.Narrow T) («from» : draw.numbers.Seeds)
  (sets : Slice Std.U32) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (span : (Std.Usize × Std.Usize)) :
  Result ((draw.numbers.Narrow T) × long.Reader)
  := do
  let i := alloc.vec.Vec.len «from».held
  let i1 ← i - «from».first
  let i2 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize draw.kernels.GROUP i1
  draw.numbers.Narrow.read_loop kernelsNumberInst
    { start := 0#usize, «end» := i2 } self «from».held «from».primes
    «from».first sets streams reader span

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::weigh]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Narrow.weigh_loop.body
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (i : Std.Usize) (r : draw.numbers.Rows T)
  («from» : draw.numbers.Seeds) (sets : Slice Std.U32) (count : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec T) (weights : Slice draw.numbers.Weights) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (Slice draw.numbers.Weights)) ((draw.numbers.Rows T) × (alloc.vec.Vec T) ×
    (Slice draw.numbers.Weights)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, v, weights))
  | some s =>
    let (w, index_mut_back) ← Slice.index_mut_usize weights s
    let s1 := alloc.vec.Vec.deref «from».held
    let (w1, w2) ← draw.numbers.Weights.group w sets s1 «from».first
    let i1 ← s * len
    let i2 ← s + 1#usize
    let i3 ← i2 * len
    let (s2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v
        { start := i1, «end» := i3 }
    let s3 := alloc.vec.Vec.deref r.all
    let s4 ← draw.kernels.narrow M W kernelsNumberInst s2 s3 i w1 count
    let v1 := index_mut_back1 s4
    let s5 := index_mut_back w2
    ok (cont (iter1, v1, s5))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::weigh]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Narrow.weigh_loop
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (r : draw.numbers.Rows T) (v : alloc.vec.Vec T)
  (weights : Slice draw.numbers.Weights) («from» : draw.numbers.Seeds)
  (sets : Slice Std.U32) (count : Std.Usize) (len : Std.Usize) :
  Result ((draw.numbers.Rows T) × (alloc.vec.Vec T) × (Slice
    draw.numbers.Weights))
  := do
  loop
    (fun (iter1, v1, weights1) => draw.numbers.Narrow.weigh_loop.body M W
      kernelsNumberInst i r «from» sets count len iter1 v1 weights1)
    (iter, v, weights)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::weigh]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Narrow.weigh
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (self : draw.numbers.Narrow T)
  (weights : Slice draw.numbers.Weights) («from» : draw.numbers.Seeds)
  (sets : Slice Std.U32) (count : Std.Usize) :
  Result ((draw.numbers.Narrow T) × (Slice draw.numbers.Weights))
  := do
  let len ← M * self.room
  let i := Slice.len weights
  let (r, v, weights1) ←
    draw.numbers.Narrow.weigh_loop M W kernelsNumberInst
      { start := 0#usize, «end» := i } self.room self.x self.sums weights
      «from» sets count len
  ok ({ self with x := r, sums := v }, weights1)

/-- [seed_engine::draw::numbers::join_small]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.join_small_loop.body
  (both : Slice Std.U128) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (over_p : Slice Std.U64)
  (over_q : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U32)) ((Slice Std.U64) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (over_p, over_q))
  | some i =>
    let i1 ← room + i
    let i2 ← Slice.index_usize both i1
    let i3 ← i2 >>> 32#i32
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← fq.reduce_word i4
    let high ← mldsa.ring.mul i5 4193792#u32
    let i6 ← Slice.index_usize both i
    let i7 ← prime.reduce i6
    let s ← Slice.update over_p i i7
    let i8 ← room + i
    let i9 ← Slice.index_usize both i8
    let i10 ← lift (UScalar.cast .U32 i9)
    let i11 ← lift (UScalar.cast .U64 i10)
    let i12 ← mldsa.ring.reduce i11
    let i13 ← mldsa.ring.add high i12
    let s1 ← Slice.update over_q i i13
    ok (cont (iter1, s, s1))

/-- [seed_engine::draw::numbers::join_small]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.join_small_loop
  (iter : core.ops.range.Range Std.Usize) (both : Slice Std.U128)
  (over_p : Slice Std.U64) (over_q : Slice Std.U32) (room : Std.Usize) :
  Result ((Slice Std.U64) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, over_p1, over_q1) => draw.numbers.join_small_loop.body both
      room iter1 over_p1 over_q1)
    (iter, over_p, over_q)

/-- [seed_engine::draw::numbers::join_small]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.join_small
  (both : Slice Std.U128) (over_p : Slice Std.U64) (over_q : Slice Std.U32) :
  Result ((Slice Std.U64) × (Slice Std.U32))
  := do
  let room := Slice.len over_q
  draw.numbers.join_small_loop { start := 0#usize, «end» := room } both over_p
    over_q room

/-- [seed_engine::draw::numbers::join_up]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.join_up_loop.body
  (halves : Slice Std.U64) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← room + i
    let i2 ← Slice.index_usize halves i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i3 <<< 24#i32
    let i5 ← Slice.index_usize halves i
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← lift (core.num.U128.wrapping_add i4 i6)
    let i8 ← prime.reduce i7
    let s ← Slice.update out i i8
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::join_up]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.join_up_loop
  (iter : core.ops.range.Range Std.Usize) (halves : Slice Std.U64)
  (out : Slice Std.U64) (room : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.join_up_loop.body halves room iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::numbers::join_up]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.join_up
  (halves : Slice Std.U64) (out : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len halves
  let room ← i / 2#usize
  draw.numbers.join_up_loop { start := 0#usize, «end» := room } halves out room

/-- [seed_engine::draw::numbers::gather]: loop body 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.gather_loop0_loop0.body
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (sums : Slice T) (room : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some c =>
    let i1 ← M * W
    let i2 ← i / W
    let i3 ← i1 * i2
    let i4 ← W * c
    let i5 ← i3 + i4
    let i6 ← i % W
    let i7 ← i5 + i6
    let t ← Slice.index_usize sums i7
    let i8 ← kernelsNumberInst.wide t
    let i9 ← c * room
    let i10 ← i9 + i
    let s ← Slice.update run1 i10 i8
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::gather]: loop 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.gather_loop0_loop0
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (iter : core.ops.range.Range Std.Usize)
  (run1 : Slice Std.U64) (sums : Slice T) (room : Std.Usize) (i : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, run2) => draw.numbers.gather_loop0_loop0.body M W
      kernelsNumberInst sums room i iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::numbers::gather]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.gather_loop0.body
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (sums : Slice T) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some i =>
    let run2 ←
      draw.numbers.gather_loop0_loop0 M W kernelsNumberInst
        { start := 0#usize, «end» := M } run1 sums room i
    ok (cont (iter1, run2))

/-- [seed_engine::draw::numbers::gather]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.gather_loop0
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (iter : core.ops.range.Range Std.Usize)
  (run1 : Slice Std.U64) (sums : Slice T) (room : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, run2) => draw.numbers.gather_loop0.body M W kernelsNumberInst
      sums room iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::numbers::gather]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[reducible]
def _root_.seed_engine.draw.numbers.gather
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (run1 : Slice Std.U64) (sums : Slice T)
  (room : Std.Usize) (count : Std.Usize) :
  Result (Slice Std.U64)
  := do
  draw.numbers.gather_loop0 M W kernelsNumberInst
    { start := 0#usize, «end» := count } run1 sums room

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::put]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Narrow.put_loop.body
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (room : Std.Usize) (v : alloc.vec.Vec T)
  («at» : Std.Usize) (count : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  (v3 : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64))) ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    (alloc.vec.Vec (draw.Part Std.U64))) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, v3))
  | some s =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let i ← s * len
    let i1 ← s + 1#usize
    let i2 ← i1 * len
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v
        { start := i, «end» := i2 }
    let s3 ← draw.numbers.gather M W kernelsNumberInst s1 s2 room count
    let (v4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (draw.Part Std.U64))) v2 s
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let i3 ← s + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v3
        i3
    let v5 := deref_mut_back s3
    let s5 := alloc.vec.Vec.deref v5
    let (i5, s6) ←
      draw.spread core.marker.CopyU64 s4 i4 s5 (M, room) «at» count
    let i6 ← s + 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v3 i6
    let v6 := index_mut_back1 i5
    let v7 := deref_mut_back1 s6
    let v8 := index_mut_back v7
    ok (cont (iter1, v5, v8, v6))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::put]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Narrow.put_loop
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (iter : core.ops.range.Range Std.Usize)
  (room : Std.Usize) (v : alloc.vec.Vec T) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  (v3 : alloc.vec.Vec Std.Usize) («at» : Std.Usize) (count : Std.Usize)
  (len : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec (alloc.vec.Vec (draw.Part
    Std.U64))) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, v4, v5, v6) => draw.numbers.Narrow.put_loop.body M W
      kernelsNumberInst room v «at» count len iter1 v4 v5 v6)
    (iter, v1, v2, v3)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Narrow<T>}::put]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Narrow.put
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (self : draw.numbers.Narrow T)
  («to» : draw.numbers.Wires) («at» : Std.Usize) (count : Std.Usize) :
  Result ((draw.numbers.Narrow T) × draw.numbers.Wires)
  := do
  let len ← M * self.room
  let i := alloc.vec.Vec.len «to».rings
  let (v, v1, v2) ←
    draw.numbers.Narrow.put_loop M W kernelsNumberInst
      { start := 0#usize, «end» := i } self.room self.sums self.run «to».rings
      «to».next «at» count len
  let s := alloc.vec.Vec.deref self.halves
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s2 ← draw.numbers.join_up s s1
  let s3 := alloc.vec.Vec.deref self.both
  let v3 := deref_mut_back s2
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self.low)
  let (s6, s7) ← draw.numbers.join_small s3 s4 s5
  let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut «to».residues)
  let v4 := deref_mut_back2 s7
  let s9 := alloc.vec.Vec.deref v4
  let (_, s10) ←
    draw.spread core.marker.CopyU32 s8 0#usize s9 (1#usize, self.room) «at»
      count
  let (s11, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut «to».primes)
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
      0#usize
  let v5 := deref_mut_back1 s6
  let s12 := alloc.vec.Vec.deref v5
  let (i2, s13) ←
    draw.spread core.marker.CopyU64 s11 i1 s12 (1#usize, self.room) «at» count
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      v2 0#usize
  let v6 := deref_mut_back4 s13
  let v7 := deref_mut_back3 s10
  let v8 := index_mut_back i2
  ok ({ self with low := v4, run := v5 },
    { rings := v1, primes := v6, residues := v7, next := v8 })

/-- [seed_engine::draw::numbers::gather_wide]: loop body 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.gather_wide_loop0_loop0.body
  (M : Std.Usize) (sums : Slice draw.kernels.Total) (room : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (run1 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some c =>
    let i1 ← i / draw.kernels.SIDE
    let i2 ← M * i1
    let i3 ← i2 + c
    let t ← Slice.index_usize sums i3
    let i4 ← i % draw.kernels.SIDE
    let i5 ← draw.kernels.Total.lane t i4
    let i6 ← c * room
    let i7 ← i6 + i
    let s ← Slice.update run1 i7 i5
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::gather_wide]: loop 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.gather_wide_loop0_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (run1 : Slice Std.U64) (sums : Slice draw.kernels.Total) (room : Std.Usize)
  (i : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, run2) => draw.numbers.gather_wide_loop0_loop0.body M sums room
      i iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::numbers::gather_wide]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.gather_wide_loop0.body
  (M : Std.Usize) (sums : Slice draw.kernels.Total) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some i =>
    let run2 ←
      draw.numbers.gather_wide_loop0_loop0 M { start := 0#usize, «end» := M }
        run1 sums room i
    ok (cont (iter1, run2))

/-- [seed_engine::draw::numbers::gather_wide]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.gather_wide_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (run1 : Slice Std.U64) (sums : Slice draw.kernels.Total) (room : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, run2) => draw.numbers.gather_wide_loop0.body M sums room iter1
      run2)
    (iter, run1)

/-- [seed_engine::draw::numbers::gather_wide]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[reducible]
def _root_.seed_engine.draw.numbers.gather_wide
  (M : Std.Usize) (run1 : Slice Std.U64) (sums : Slice draw.kernels.Total)
  (room : Std.Usize) (count : Std.Usize) :
  Result (Slice Std.U64)
  := do
  draw.numbers.gather_wide_loop0 M { start := 0#usize, «end» := count } run1
    sums room

/-- [seed_engine::draw::numbers::{impl core::ops::drop::Drop for seed_engine::draw::numbers::Wide}::drop]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.Insts.CoreOpsDropDrop.drop
  (self : draw.numbers.Wide) : Result draw.numbers.Wide := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.x.all
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      8#usize (zeroize.Zeroize.Blanket
      draw.kernels.Cell.Insts.ZeroizeDefaultIsZeroes)) self.split
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      draw.kernels.Total.Insts.ZeroizeDefaultIsZeroes) self.sums
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.totals
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.ups
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.run
  ok
    {
      self
        with
        x := { self.x with all := v },
        split := v1,
        sums := v2,
        totals := v3,
        ups := v4,
        run := v5
    }

/-- [seed_engine::draw::numbers::strings]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.strings (unit : program.Unit) : Result Bool := do
  match unit with
  | program.Unit.Word => ok false
  | program.Unit.String => ok false
  | program.Unit.Number _ => ok false
  | program.Unit.Up => ok false
  | program.Unit.Prime => ok true
  | program.Unit.Down => ok true
  | program.Unit.Small => ok false
  | program.Unit.Short => ok false
  | program.Unit.Large => ok false

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::new]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.new
  (unit : program.Unit) (slots : Std.Usize) (m : Std.Usize) (room : Std.Usize)
  (own : Bool) :
  Result draw.numbers.Wide
  := do
  let cells ← room / draw.kernels.SIDE
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 room
  let i ← program.Unit.bytes unit 1#usize
  let c ← draw.kernels.Cell.Insts.CoreDefaultDefault.default
  let a := Array.repeat 8#usize c
  let i1 ← lift (UScalar.cast_fromBool .Usize (slots > 0#usize))
  let i2 ← i1 * cells
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize
      draw.kernels.Cell.Insts.CoreCloneClone) a i2
  let t ← draw.kernels.Total.Insts.CoreDefaultDefault.default
  let i3 ← slots * m
  let i4 ← i3 * cells
  let v2 ← alloc.vec.from_elem draw.kernels.Total.Insts.CoreCloneClone t i4
  let b ← draw.numbers.strings unit
  let i5 ← lift (UScalar.cast_fromBool .Usize b)
  let i6 ← i5 * 2#usize
  let i7 ← i6 * room
  let v3 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i7
  let b1 ← program.Unit.Insts.CoreCmpPartialEqUnit.eq unit program.Unit.Up
  let i8 ← lift (UScalar.cast_fromBool .Usize b1)
  let i9 ← i8 * 2#usize
  let i10 ← i9 * room
  let v4 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i10
  let i11 ← m * room
  let v5 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i11
  ok
    {
      unit,
      room,
      own,
      x := { all := v, first := 0#usize, size := i },
      split := v1,
      sums := v2,
      totals := v3,
      ups := v4,
      run := v5
    }

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::clear]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.clear
  (self : draw.numbers.Wide) : Result draw.numbers.Wide := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sums)
  let t ← draw.kernels.Total.Insts.CoreDefaultDefault.default
  let s1 ← core.slice.Slice.fill draw.kernels.Total.Insts.CoreCloneClone s t
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.totals)
  let s3 ← core.slice.Slice.fill core.clone.CloneU128 s2 0#u128
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self.ups)
  let s5 ← core.slice.Slice.fill core.clone.CloneU64 s4 0#u64
  let v := deref_mut_back s1
  let v1 := deref_mut_back1 s3
  let v2 := deref_mut_back2 s5
  ok { self with sums := v, totals := v1, ups := v2 }

/-- [seed_engine::draw::numbers::add_strings]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.add_strings_loop0.body
  (x : Slice Std.U64) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some i =>
    let i1 ← Slice.index_usize totals i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (UScalar.cast .U128 weight)
    let i5 ← lift (core.num.U128.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U128.wrapping_add i1 i5)
    let s ← Slice.update totals i i6
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::add_strings]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.add_strings_loop0
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128)
  (x : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, totals1) => draw.numbers.add_strings_loop0.body x weight iter1
      totals1)
    (iter, totals)

/-- [seed_engine::draw::numbers::add_strings]: loop body 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.add_strings_loop1.body
  (x : Slice Std.U64) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some i =>
    let i1 ← room + i
    let i2 ← Slice.index_usize totals i1
    let i3 ← Slice.index_usize x i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← lift (core.num.U128.wrapping_add i2 i4)
    let i6 ← room + i
    let s ← Slice.update totals i6 i5
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::add_strings]: loop 1:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.add_strings_loop1
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128)
  (x : Slice Std.U64) (room : Std.Usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, totals1) => draw.numbers.add_strings_loop1.body x room iter1
      totals1)
    (iter, totals)

/-- [seed_engine::draw::numbers::add_strings]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.add_strings
  (totals : Slice Std.U128) (x : Slice Std.U64) (weight : Std.U64) (own : Bool)
  :
  Result (Slice Std.U128)
  := do
  let i := Slice.len totals
  let room ← i / 2#usize
  let i1 := Slice.len x
  let totals1 ←
    draw.numbers.add_strings_loop0 { start := 0#usize, «end» := i1 } totals x
      weight
  let i2 ← lift (UScalar.cast_fromBool .Usize own)
  let i3 := Slice.len x
  let i4 ← i2 * i3
  draw.numbers.add_strings_loop1 { start := 0#usize, «end» := i4 } totals1 x
    room

/-- [seed_engine::draw::numbers::refused]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.refused_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize) («over» : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize x i
    let i3 ← prime.ROOM
    let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
    let i5 ← lift (~~~ i4)
    let i6 ← lift (i1 &&& i5)
    let over1 ← lift («over» ||| i6)
    ok (cont (iter1, over1))

/-- [seed_engine::draw::numbers::refused]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.refused_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) («over» : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => draw.numbers.refused_loop.body x iter1 over1)
    (iter, «over»)

/-- [seed_engine::draw::numbers::refused]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.refused (x : Slice Std.U64) : Result Bool := do
  let i := Slice.len x
  let «over» ← draw.numbers.refused_loop { start := 0#usize, «end» := i } x 0#u64
  let i1 ← «over» >>> 63#i32
  let i2 ← ct.open core.marker.CopyU64 i1
  ok (i2 = 1#u64)

/-- [seed_engine::draw::numbers::mend]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.mend_loop.body
  (keys1 : keys.Keys) (key : Array Std.U8 64#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let b ← prime.fits i1
    if b
    then ok (cont (iter1, x))
    else
      let i2 ← 2#usize * i
      let i3 ← «at» + i2
      let i4 ← long.spare_wide keys1.terms.long key i3
      let s ← Slice.update x i i4
      ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::mend]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.mend_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (key : Array Std.U8 64#usize) («at» : Std.Usize) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => draw.numbers.mend_loop.body keys1 key «at» iter1 x1)
    (iter, x)

/-- [seed_engine::draw::numbers::mend]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.mend
  (keys1 : keys.Keys) (key : Array Std.U8 64#usize) («at» : Std.Usize)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let b ← draw.numbers.refused x
  let i ← if b
          then ok (Slice.len x)
          else ok 0#usize
  draw.numbers.mend_loop { start := 0#usize, «end» := i } keys1 key «at» x

/-- [seed_engine::draw::numbers::down]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.down_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← prime.reduce i2
    let i4 ← prime.down i3
    let s ← Slice.update x i i4
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::down]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.down_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => draw.numbers.down_loop.body iter1 x1)
    (iter, x)

/-- [seed_engine::draw::numbers::down]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.down (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  draw.numbers.down_loop { start := 0#usize, «end» := i } x

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::second]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.second
  (self : draw.numbers.Wide) (keys1 : keys.Keys) (key : Array Std.U8 64#usize)
  («at» : Std.Usize) (count : Std.Usize) (primes : draw.numbers.Primes)
  (set : Std.U32) :
  Result draw.numbers.Wide
  := do
  let b ← program.Unit.Insts.CoreCmpPartialEqUnit.eq self.unit program.Unit.Up
  if b
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.ups)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) self.x.all { «end» := count }
    let i ← draw.numbers.Primes.of primes set
    let s2 ← draw.numbers.add_up U64.Insts.Seed_engineDrawKernelsNumber s s1 i
    let v := deref_mut_back s2
    ok { self with ups := v }
  else
    let b1 ←
      program.Unit.Insts.CoreCmpPartialEqUnit.eq self.unit program.Unit.Prime
    if b1
    then
      let i ← 4#usize * «at»
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U64) self.x.all { «end» := count }
      let s1 ← draw.numbers.mend keys1 key i s
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.totals)
      let v := index_mut_back s1
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U64) v { «end» := count }
      let i1 ← draw.numbers.Primes.of primes set
      let s4 ← draw.numbers.add_strings s2 s3 i1 self.own
      let v1 := deref_mut_back s4
      ok { self with x := { self.x with all := v }, totals := v1 }
    else
      let b2 ←
        program.Unit.Insts.CoreCmpPartialEqUnit.eq self.unit program.Unit.Down
      if b2
      then
        let i ← 4#usize * «at»
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U64) self.x.all { «end» := count }
        let s1 ← draw.numbers.mend keys1 key i s
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.totals)
        let v := index_mut_back s1
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U64) v { «end» := count }
        let i1 ← draw.numbers.Primes.of primes set
        let s4 ← draw.numbers.add_strings s2 s3 i1 self.own
        let (s5, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U64) v { «end» := count }
        let s6 ← draw.numbers.down s5
        let v1 := index_mut_back1 s6
        let v2 := deref_mut_back s4
        ok { self with x := { self.x with all := v1 }, totals := v2 }
      else ok self

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::part]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.part
  (self : draw.numbers.Wide) (g : Std.Usize) (count : Std.Usize) :
  Result draw.numbers.Wide
  := do
  let b ← alloc.vec.Vec.is_empty Global self.split
  if b
  then ok self
  else
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.split)
    let s1 := alloc.vec.Vec.deref self.x.all
    let s2 ← draw.kernels.split s g s1 count
    let v := deref_mut_back s2
    ok { self with split := v }

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::read]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Wide.read_loop.body
  (v : alloc.vec.Vec Std.Usize) (p : draw.numbers.Primes) (i : Std.Usize)
  (keys1 : keys.Keys) (streams : Slice (Array Std.U8 64#usize))
  (i1 : Std.Usize) (i2 : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : draw.numbers.Wide)
  (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.numbers.Wide ×
    long.Reader) (draw.numbers.Wide × long.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, reader))
  | some g =>
    let i3 ← i + g
    let «at» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i3
    let a ← Slice.index_usize streams «at»
    let (reader1, r) ←
      long.Reader.pour (draw.numbers.Rows.Insts.Seed_engineExtSink
        U64.Insts.Seed_engineDrawKernelsNumber) reader a i1 i2 self.x
    let a1 ← Slice.index_usize streams «at»
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        keys1.sets «at»
    let self1 ←
      draw.numbers.Wide.second { self with x := r } keys1 a1 i1 count p i4
    let self2 ← draw.numbers.Wide.part self1 g count
    ok (cont (iter1, self2, reader1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::read]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Wide.read_loop
  (iter : core.ops.range.Range Std.Usize) (self : draw.numbers.Wide)
  (v : alloc.vec.Vec Std.Usize) (p : draw.numbers.Primes) (i : Std.Usize)
  (keys1 : keys.Keys) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (i1 : Std.Usize) (i2 : Std.Usize) (count : Std.Usize)
  :
  Result (draw.numbers.Wide × long.Reader)
  := do
  loop
    (fun (iter1, self1, reader1) => draw.numbers.Wide.read_loop.body v p i
      keys1 streams i1 i2 count iter1 self1 reader1)
    (iter, self, reader)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::read]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.read
  (self : draw.numbers.Wide) («from» : draw.numbers.Seeds) (keys1 : keys.Keys)
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (span : (Std.Usize × Std.Usize)) :
  Result (draw.numbers.Wide × long.Reader)
  := do
  let i ← 16#usize / self.x.size
  let (i1, i2) := span
  let count ← i * i2
  let i3 := alloc.vec.Vec.len «from».held
  let i4 ← i3 - «from».first
  let i5 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize draw.kernels.GROUP i4
  draw.numbers.Wide.read_loop { start := 0#usize, «end» := i5 } self
    «from».held «from».primes «from».first keys1 streams reader i1 i2 count

/-- [seed_engine::draw::numbers::lower]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.lower_loop.body
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some i =>
    let i1 ← Slice.index_usize totals i
    let i2 ← draw.numbers.reduce i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let s ← Slice.update totals i i3
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::lower]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.lower_loop
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, totals1) => draw.numbers.lower_loop.body iter1 totals1)
    (iter, totals)

/-- [seed_engine::draw::numbers::lower]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.lower
  (totals : Slice Std.U128) : Result (Slice Std.U128) := do
  let i := Slice.len totals
  draw.numbers.lower_loop { start := 0#usize, «end» := i } totals

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::lower]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.lower
  (self : draw.numbers.Wide) (first : Std.Usize) (count : Std.Usize) :
  Result draw.numbers.Wide
  := do
  let b ← draw.numbers.strings self.unit
  if b
  then
    let i ← first + draw.kernels.GROUP
    let i1 ← draw.numbers.SPAN
    let b1 ← core.num.Usize.is_multiple_of i i1
    if b1
    then
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U128) self.totals { «end» := count }
      let s1 ← draw.numbers.lower s
      let v := index_mut_back s1
      ok { self with totals := v }
    else ok self
  else ok self

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::weigh]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Wide.weigh_loop.body
  (M : Std.Usize) (v : alloc.vec.Vec (Array draw.kernels.Cell 8#usize))
  («from» : draw.numbers.Seeds) (sets : Slice Std.U32) (count : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec draw.kernels.Total)
  (weights : Slice draw.numbers.Weights) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.kernels.Total) × (Slice draw.numbers.Weights)) ((alloc.vec.Vec
    draw.kernels.Total) × (Slice draw.numbers.Weights)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, weights))
  | some s =>
    let (w, index_mut_back) ← Slice.index_mut_usize weights s
    let s1 := alloc.vec.Vec.deref «from».held
    let (w1, w2) ← draw.numbers.Weights.group w sets s1 «from».first
    let i ← s * len
    let i1 ← s + 1#usize
    let i2 ← i1 * len
    let (s2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        draw.kernels.Total) v1 { start := i, «end» := i2 }
    let s3 := alloc.vec.Vec.deref v
    let s4 ← draw.kernels.wide M s2 s3 w1 count
    let v2 := index_mut_back1 s4
    let s5 := index_mut_back w2
    ok (cont (iter1, v2, s5))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::weigh]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Wide.weigh_loop
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array draw.kernels.Cell 8#usize))
  (v1 : alloc.vec.Vec draw.kernels.Total)
  (weights : Slice draw.numbers.Weights) («from» : draw.numbers.Seeds)
  (sets : Slice Std.U32) (count : Std.Usize) (len : Std.Usize) :
  Result ((alloc.vec.Vec draw.kernels.Total) × (Slice draw.numbers.Weights))
  := do
  loop
    (fun (iter1, v2, weights1) => draw.numbers.Wide.weigh_loop.body M v «from»
      sets count len iter1 v2 weights1)
    (iter, v1, weights)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::weigh]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.weigh
  (M : Std.Usize) (self : draw.numbers.Wide)
  (weights : Slice draw.numbers.Weights) («from» : draw.numbers.Seeds)
  (sets : Slice Std.U32) (count : Std.Usize) :
  Result (draw.numbers.Wide × (Slice draw.numbers.Weights))
  := do
  let i ← self.room / draw.kernels.SIDE
  let len ← M * i
  let i1 := Slice.len weights
  let (v, weights1) ←
    draw.numbers.Wide.weigh_loop M { start := 0#usize, «end» := i1 } 
      self.split self.sums weights «from» sets count len
  ok ({ self with sums := v }, weights1)

/-- [seed_engine::draw::numbers::join_strings]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.join_strings_loop.body
  (totals : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize totals i
    let i2 ← draw.numbers.reduce i1
    let s ← Slice.update out i i2
    ok (cont (iter1, s))

/-- [seed_engine::draw::numbers::join_strings]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.join_strings_loop
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.join_strings_loop.body totals iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::numbers::join_strings]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.join_strings
  (totals : Slice Std.U128) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len totals
  draw.numbers.join_strings_loop { start := 0#usize, «end» := i } totals out

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::put]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Wide.put_loop.body
  (M : Std.Usize) (room : Std.Usize) (v : alloc.vec.Vec draw.kernels.Total)
  («at» : Std.Usize) (count : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  (v3 : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64))) ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    (alloc.vec.Vec (draw.Part Std.U64))) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, v3))
  | some s =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let i ← s * len
    let i1 ← s + 1#usize
    let i2 ← i1 * len
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        draw.kernels.Total) v { start := i, «end» := i2 }
    let s3 ← draw.numbers.gather_wide M s1 s2 room count
    let (v4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (draw.Part Std.U64))) v2 s
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let i3 ← s + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v3
        i3
    let v5 := deref_mut_back s3
    let s5 := alloc.vec.Vec.deref v5
    let (i5, s6) ←
      draw.spread core.marker.CopyU64 s4 i4 s5 (M, room) «at» count
    let i6 ← s + 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v3 i6
    let v6 := index_mut_back1 i5
    let v7 := deref_mut_back1 s6
    let v8 := index_mut_back v7
    ok (cont (iter1, v5, v8, v6))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::put]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Wide.put_loop
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize) (room : Std.Usize)
  (v : alloc.vec.Vec draw.kernels.Total) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  (v3 : alloc.vec.Vec Std.Usize) («at» : Std.Usize) (count : Std.Usize)
  (len : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec (alloc.vec.Vec (draw.Part
    Std.U64))) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, v4, v5, v6) => draw.numbers.Wide.put_loop.body M room v «at»
      count len iter1 v4 v5 v6)
    (iter, v1, v2, v3)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Wide}::put]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Wide.put
  (M : Std.Usize) (self : draw.numbers.Wide) («to» : draw.numbers.Wires)
  («at» : Std.Usize) (count : Std.Usize) :
  Result (draw.numbers.Wide × draw.numbers.Wires)
  := do
  let i ← self.room / draw.kernels.SIDE
  let len ← M * i
  let i1 := alloc.vec.Vec.len «to».rings
  let (v, v1, v2) ←
    draw.numbers.Wide.put_loop M { start := 0#usize, «end» := i1 } self.room
      self.sums self.run «to».rings «to».next «at» count len
  let s := alloc.vec.Vec.deref self.totals
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s2 ← draw.numbers.join_strings s s1
  let s3 := alloc.vec.Vec.deref self.ups
  let v3 := deref_mut_back s2
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s5 ← draw.numbers.join_up s3 s4
  let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut «to».primes)
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
      0#usize
  let v4 := deref_mut_back1 s5
  let s7 := alloc.vec.Vec.deref v4
  let (i3, s8) ←
    draw.spread core.marker.CopyU64 s6 i2 s7 (1#usize, self.room) «at» count
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      v2 0#usize
  let v5 := deref_mut_back2 s8
  let v6 := index_mut_back i3
  ok ({ self with run := v4 },
    { «to» with rings := v1, primes := v5, next := v6 })

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::narrow_run]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Task.narrow_run_loop.body
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (v : alloc.vec.Vec Std.Usize)
  (p : draw.numbers.Primes) (sets : Slice Std.U32)
  (streams : Slice (Array Std.U8 64#usize)) (span : (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v1 : alloc.vec.Vec draw.numbers.Weights) («at» : draw.numbers.Narrow T)
  (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec draw.numbers.Weights) × (draw.numbers.Narrow T) ×
    long.Reader) (Std.Usize × (alloc.vec.Vec draw.numbers.Weights) ×
    (draw.numbers.Narrow T) × long.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, v1, «at», reader))
  | some group =>
    let i1 ← draw.kernels.GROUP * group
    let (at1, reader1) ←
      draw.numbers.Narrow.read kernelsNumberInst «at»
        { held := v, primes := p, first := i1 } sets streams reader span
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let i2 ← 16#usize / at1.x.size
    let (_, i3) := span
    let i4 ← i2 * i3
    let (at2, s1) ←
      draw.numbers.Narrow.weigh M W kernelsNumberInst at1 s
        { held := v, primes := p, first := i1 } sets i4
    let v2 := deref_mut_back s1
    ok (cont (iter1, i1, v2, at2, reader1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::narrow_run]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Task.narrow_run_loop
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (p : draw.numbers.Primes) (i : Std.Usize)
  (v1 : alloc.vec.Vec draw.numbers.Weights) («at» : draw.numbers.Narrow T)
  (sets : Slice Std.U32) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (span : (Std.Usize × Std.Usize)) :
  Result (Std.Usize × (alloc.vec.Vec draw.numbers.Weights) ×
    (draw.numbers.Narrow T) × long.Reader)
  := do
  loop
    (fun (iter1, i1, v2, at1, reader1) =>
      draw.numbers.Task.narrow_run_loop.body M W kernelsNumberInst v p sets
      streams span iter1 i1 v2 at1 reader1)
    (iter, i, v1, «at», reader)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::narrow_run]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Task.narrow_run
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (self : draw.numbers.Task)
  («at» : draw.numbers.Narrow T) (sets : Slice Std.U32)
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (span : (Std.Usize × Std.Usize)) :
  Result (draw.numbers.Task × (draw.numbers.Narrow T) × long.Reader)
  := do
  let at1 ← draw.numbers.Narrow.clear kernelsNumberInst «at»
  let i := alloc.vec.Vec.len self.seeds.held
  let i1 ← core.num.Usize.div_ceil i draw.kernels.GROUP
  let (i2, v, at2, reader1) ←
    draw.numbers.Task.narrow_run_loop M W kernelsNumberInst
      { start := 0#usize, «end» := i1 } self.seeds.held self.seeds.primes
      self.seeds.first self.weights at1 sets streams reader span
  ok ({ self with seeds := { self.seeds with first := i2 }, weights := v },
    at2, reader1)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::narrow]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Task.narrow_loop.body
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (keys1 : keys.Keys) (u : program.Use)
  (f : program.Family) (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (i2 : Std.Usize) (i3 : Std.Usize) (streams : Slice (Array Std.U8 64#usize))
  (each : Std.Usize) (blocks : Std.Usize) (chunk : Std.Usize)
  (s : draw.numbers.Seeds) (v : alloc.vec.Vec draw.numbers.Weights)
  (w : draw.numbers.Wires) (reader : long.Reader)
  («at» : draw.numbers.Narrow T) («from» : Std.Usize) :
  Result (ControlFlow (draw.numbers.Seeds × (alloc.vec.Vec
    draw.numbers.Weights) × draw.numbers.Wires × long.Reader ×
    (draw.numbers.Narrow T) × Std.Usize) (draw.numbers.Seeds × (alloc.vec.Vec
    draw.numbers.Weights) × draw.numbers.Wires × long.Reader))
  := do
  if «from» < blocks
  then
    let «to» ←
      draw.run_end chunk
        {
          stream := u,
          family := f,
          unit := u1,
          slot := i,
          also := i1,
          «name» := p,
          copy := o,
          apart := b,
          len := i2,
          start := i3
        } «from» blocks
    let s1 := alloc.vec.Vec.deref keys1.sets
    let i4 ← i3 + «from»
    let i5 ← «to» - «from»
    let (self, at1, reader1) ←
      draw.numbers.Task.narrow_run M W kernelsNumberInst
        { seeds := s, weights := v, wires := w } «at» s1 streams reader (i4,
        i5)
    let i6 ← each * «from»
    let i7 ← «to» - «from»
    let i8 ← each * i7
    let (at2, w1) ←
      draw.numbers.Narrow.put M W kernelsNumberInst at1 self.wires i6 i8
    ok (cont (self.seeds, self.weights, w1, reader1, at2, «to»))
  else ok (done (s, v, w, reader))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::narrow]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Task.narrow_loop
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (s : draw.numbers.Seeds)
  (v : alloc.vec.Vec draw.numbers.Weights) (w : draw.numbers.Wires)
  (keys1 : keys.Keys) (u : program.Use) (f : program.Family)
  (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (i2 : Std.Usize) (i3 : Std.Usize) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (each : Std.Usize) (blocks : Std.Usize)
  (chunk : Std.Usize) («at» : draw.numbers.Narrow T) («from» : Std.Usize) :
  Result (draw.numbers.Seeds × (alloc.vec.Vec draw.numbers.Weights) ×
    draw.numbers.Wires × long.Reader)
  := do
  loop
    (fun (s1, v1, w1, reader1, at1, from1) =>
      draw.numbers.Task.narrow_loop.body M W kernelsNumberInst keys1 u f u1 i
      i1 p o b i2 i3 streams each blocks chunk s1 v1 w1 reader1 at1 from1)
    (s, v, w, reader, «at», «from»)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::narrow]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Task.narrow
  {T : Type} (M : Std.Usize) (W : Std.Usize) (kernelsNumberInst :
  draw.kernels.Number T) (self : draw.numbers.Task) (keys1 : keys.Keys)
  (region : program.Region) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) :
  Result (draw.numbers.Task × long.Reader)
  := do
  let i ← program.Unit.bytes region.unit 1#usize
  let each ← 16#usize / i
  let slots := alloc.vec.Vec.len self.weights
  let blocks ← core.num.Usize.div_ceil region.len each
  let chunk ← draw.numbers.narrow_chunk reader slots
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize blocks chunk
  let i2 ← each * i1
  let i3 ← core.num.Usize.div_ceil i2 draw.kernels.BLOCK
  let room ← draw.kernels.BLOCK * i3
  let «at» ← draw.numbers.Narrow.new kernelsNumberInst region.unit slots M room
  let (s, v, w, reader1) ←
    draw.numbers.Task.narrow_loop M W kernelsNumberInst self.seeds self.weights
      self.wires keys1 region.stream region.family region.unit region.slot
      region.also region.name region.copy region.apart region.len region.start
      streams reader each blocks chunk «at» 0#usize
  ok ({ seeds := s, weights := v, wires := w }, reader1)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::wide_run]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Task.wide_run_loop.body
  (M : Std.Usize) (v : alloc.vec.Vec Std.Usize) (p : draw.numbers.Primes)
  (keys1 : keys.Keys) (streams : Slice (Array Std.U8 64#usize)) (i : Std.Usize)
  (i1 : Std.Usize) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (i2 : Std.Usize) (v1 : alloc.vec.Vec draw.numbers.Weights)
  («at» : draw.numbers.Wide) (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec draw.numbers.Weights) × draw.numbers.Wide × long.Reader)
    (Std.Usize × (alloc.vec.Vec draw.numbers.Weights) × draw.numbers.Wide ×
    long.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i2, v1, «at», reader))
  | some group =>
    let i3 ← draw.kernels.GROUP * group
    let (at1, reader1) ←
      draw.numbers.Wide.read «at» { held := v, primes := p, first := i3 } keys1
        streams reader (i, i1)
    let i4 ← draw.kernels.GROUP * group
    let at2 ← draw.numbers.Wide.lower at1 i4 count
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 := alloc.vec.Vec.deref keys1.sets
    let (at3, s2) ←
      draw.numbers.Wide.weigh M at2 s { held := v, primes := p, first := i3 }
        s1 count
    let v2 := deref_mut_back s2
    ok (cont (iter1, i3, v2, at3, reader1))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::wide_run]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Task.wide_run_loop
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (p : draw.numbers.Primes) (i : Std.Usize)
  (v1 : alloc.vec.Vec draw.numbers.Weights) («at» : draw.numbers.Wide)
  (keys1 : keys.Keys) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (i1 : Std.Usize) (i2 : Std.Usize) (count : Std.Usize)
  :
  Result (Std.Usize × (alloc.vec.Vec draw.numbers.Weights) × draw.numbers.Wide
    × long.Reader)
  := do
  loop
    (fun (iter1, i3, v2, at1, reader1) => draw.numbers.Task.wide_run_loop.body
      M v p keys1 streams i1 i2 count iter1 i3 v2 at1 reader1)
    (iter, i, v1, «at», reader)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::wide_run]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Task.wide_run
  (M : Std.Usize) (self : draw.numbers.Task) («at» : draw.numbers.Wide)
  (keys1 : keys.Keys) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (span : (Std.Usize × Std.Usize)) :
  Result (draw.numbers.Task × draw.numbers.Wide × long.Reader)
  := do
  let i ← 16#usize / «at».x.size
  let (i1, i2) := span
  let count ← i * i2
  let at1 ← draw.numbers.Wide.clear «at»
  let i3 := alloc.vec.Vec.len self.seeds.held
  let i4 ← core.num.Usize.div_ceil i3 draw.kernels.GROUP
  let (i5, v, at2, reader1) ←
    draw.numbers.Task.wide_run_loop M { start := 0#usize, «end» := i4 }
      self.seeds.held self.seeds.primes self.seeds.first self.weights at1 keys1
      streams reader i1 i2 count
  ok ({ self with seeds := { self.seeds with first := i5 }, weights := v },
    at2, reader1)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::wide]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.Task.wide_loop.body
  (M : Std.Usize) (keys1 : keys.Keys) (u : program.Use) (f : program.Family)
  (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (i2 : Std.Usize) (i3 : Std.Usize) (streams : Slice (Array Std.U8 64#usize))
  (each : Std.Usize) (chunk : Std.Usize) (blocks : Std.Usize)
  (s : draw.numbers.Seeds) (v : alloc.vec.Vec draw.numbers.Weights)
  (w : draw.numbers.Wires) (reader : long.Reader) («at» : draw.numbers.Wide)
  («from» : Std.Usize) :
  Result (ControlFlow (draw.numbers.Seeds × (alloc.vec.Vec
    draw.numbers.Weights) × draw.numbers.Wires × long.Reader ×
    draw.numbers.Wide × Std.Usize) (draw.numbers.Seeds × (alloc.vec.Vec
    draw.numbers.Weights) × draw.numbers.Wires × long.Reader))
  := do
  if «from» < blocks
  then
    let «to» ←
      draw.run_end chunk
        {
          stream := u,
          family := f,
          unit := u1,
          slot := i,
          also := i1,
          «name» := p,
          copy := o,
          apart := b,
          len := i2,
          start := i3
        } «from» blocks
    let i4 ← i3 + «from»
    let i5 ← «to» - «from»
    let (self, at1, reader1) ←
      draw.numbers.Task.wide_run M { seeds := s, weights := v, wires := w }
        «at» keys1 streams reader (i4, i5)
    let i6 ← each * «from»
    let i7 ← «to» - «from»
    let i8 ← each * i7
    let (at2, w1) ← draw.numbers.Wide.put M at1 self.wires i6 i8
    ok (cont (self.seeds, self.weights, w1, reader1, at2, «to»))
  else ok (done (s, v, w, reader))

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::wide]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.Task.wide_loop
  (M : Std.Usize) (s : draw.numbers.Seeds)
  (v : alloc.vec.Vec draw.numbers.Weights) (w : draw.numbers.Wires)
  (keys1 : keys.Keys) (u : program.Use) (f : program.Family)
  (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (i2 : Std.Usize) (i3 : Std.Usize) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (each : Std.Usize) (chunk : Std.Usize)
  (blocks : Std.Usize) («at» : draw.numbers.Wide) («from» : Std.Usize) :
  Result (draw.numbers.Seeds × (alloc.vec.Vec draw.numbers.Weights) ×
    draw.numbers.Wires × long.Reader)
  := do
  loop
    (fun (s1, v1, w1, reader1, at1, from1) => draw.numbers.Task.wide_loop.body
      M keys1 u f u1 i i1 p o b i2 i3 streams each chunk blocks s1 v1 w1
      reader1 at1 from1)
    (s, v, w, reader, «at», «from»)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::wide]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Task.wide
  (M : Std.Usize) (self : draw.numbers.Task) (keys1 : keys.Keys)
  (region : program.Region) (streams : Slice (Array Std.U8 64#usize))
  (reader : long.Reader) (own : Bool) :
  Result (draw.numbers.Task × long.Reader)
  := do
  let size ← program.Unit.bytes region.unit 1#usize
  let slots := alloc.vec.Vec.len self.weights
  let each ← 16#usize / size
  let chunk ← draw.numbers.wide_chunk reader size slots
  let blocks ← core.num.Usize.div_ceil region.len each
  let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize blocks chunk
  let i1 ← each * i
  let i2 ← core.num.Usize.div_ceil i1 draw.kernels.BLOCK
  let room ← draw.kernels.BLOCK * i2
  let «at» ← draw.numbers.Wide.new region.unit slots M room own
  let (s, v, w, reader1) ←
    draw.numbers.Task.wide_loop M self.seeds self.weights self.wires keys1
      region.stream region.family region.unit region.slot region.also
      region.name region.copy region.apart region.len region.start streams
      reader each chunk blocks «at» 0#usize
  ok ({ seeds := s, weights := v, wires := w }, reader1)

/-- [seed_engine::draw::numbers::{seed_engine::draw::numbers::Task}::fill]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.Task.fill
  (self : draw.numbers.Task) (keys1 : keys.Keys) (region : program.Region)
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (width : Std.Usize) (own : Bool) :
  Result (draw.numbers.Task × long.Reader)
  := do
  let s ← keys.Terms.small keys1.terms
  match width.val with
  | 2 =>
    match s.m.val with
    | 2 =>
      draw.numbers.Task.narrow 2#usize 64#usize
        U16.Insts.Seed_engineDrawKernelsNumber self keys1 region streams reader
    | 4 =>
      draw.numbers.Task.narrow 4#usize 32#usize
        U16.Insts.Seed_engineDrawKernelsNumber self keys1 region streams reader
    | _ =>
      draw.numbers.Task.narrow 8#usize 16#usize
        U16.Insts.Seed_engineDrawKernelsNumber self keys1 region streams reader
  | 4 =>
    match s.m.val with
    | 2 =>
      draw.numbers.Task.narrow 2#usize 32#usize
        U32.Insts.Seed_engineDrawKernelsNumber self keys1 region streams reader
    | 4 =>
      draw.numbers.Task.narrow 4#usize 16#usize
        U32.Insts.Seed_engineDrawKernelsNumber self keys1 region streams reader
    | _ =>
      draw.numbers.Task.narrow 8#usize 8#usize
        U32.Insts.Seed_engineDrawKernelsNumber self keys1 region streams reader
  | _ =>
    match s.m.val with
    | 2 => draw.numbers.Task.wide 2#usize self keys1 region streams reader own
    | 4 => draw.numbers.Task.wide 4#usize self keys1 region streams reader own
    | _ => draw.numbers.Task.wide 8#usize self keys1 region streams reader own

/-- [seed_engine::draw::numbers::elements]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.elements_loop.body
  (n : Std.Usize) (count : Std.Usize) (all : alloc.vec.Vec Std.U64)
  (z : alloc.vec.Vec lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref z
    let s1 := alloc.vec.Vec.deref all
    let i1 ← 256#usize * count
    let i2 ← 256#usize * i
    let l ← lam.Lam.pack s s1 i1 i2 n
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1))

/-- [seed_engine::draw::numbers::elements]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.elements_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (count : Std.Usize)
  (all : alloc.vec.Vec Std.U64) (z : alloc.vec.Vec lam.Lam)
  (out : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.elements_loop.body n count all z iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::numbers::elements]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.elements
  (e : small.Small) (n : Std.Usize) (count : Std.Usize)
  (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  let z ← lam.Lam.powers e n
  let out := alloc.vec.Vec.with_capacity lam.Lam count
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
  let s1 ← lifts.cut s n
  let all1 := deref_mut_back s1
  let out1 ←
    draw.numbers.elements_loop { start := 0#usize, «end» := count } n count
      all1 z out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) all1
  ok out1

/-- [seed_engine::draw::numbers::of_numbers]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.of_numbers
  (plan : program.Plan) (wire1 : Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result store.Data
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes wire1
  match n.ring with
  | program.Ring.Bit => ok (store.Data.Wide all)
  | program.Ring.Residue => ok (store.Data.Wide all)
  | program.Ring.K => ok (store.Data.Wide all)
  | program.Ring.F => ok (store.Data.Wide all)
  | program.Ring.Z n1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
    let i ← program.Plan.held plan n1
    let s1 ← lifts.cut s i
    let all1 := deref_mut_back s1
    ok (store.Data.Wide all1)
  | program.Ring.L n1 =>
    let s ← keys.Terms.small plan.terms
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes wire1
    let v ← draw.numbers.elements s n1 n2.count all
    ok (store.Data.L v)
  | program.Ring.P => ok (store.Data.Wide all)
  | program.Ring.Six => ok (store.Data.Wide all)
  | program.Ring.Short => ok (store.Data.Wide all)
  | program.Ring.P26 => ok (store.Data.Wide all)
  | program.Ring.Large => ok (store.Data.Wide all)
  | program.Ring.Large6 => ok (store.Data.Wide all)

/-- [seed_engine::draw::numbers::held]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.held_loop.body
  (v : alloc.vec.Vec Std.U32) (region : program.Region)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let b ← program.Family.holds region.family i1
    if b
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::draw::numbers::held]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.held_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (region : program.Region) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.held_loop.body v region iter1 out1)
    (iter, out)

/-- [seed_engine::draw::numbers::held]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.held
  (keys1 : keys.Keys) (region : program.Region) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len keys1.sets
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := alloc.vec.Vec.len keys1.sets
  draw.numbers.held_loop { start := 0#usize, «end» := i1 } keys1.sets region
    out

/-- [seed_engine::draw::numbers::copies]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.copies_loop.body
  (v : alloc.vec.Vec program.Region) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    if c = r
    then let out1 ← alloc.vec.Vec.push out c
         ok (cont (iter1, out1))
    else
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Region) v c
      let b ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          core.cmp.PartialEqUsize r1.copy (some r)
      if b
      then let out1 ← alloc.vec.Vec.push out c
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [seed_engine::draw::numbers::copies]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.copies_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (r : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.copies_loop.body v r iter1 out1)
    (iter, out)

/-- [seed_engine::draw::numbers::copies]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.copies
  (plan : program.Plan) (r : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      plan.regions r
  let b ← program.Unit.Insts.CoreCmpPartialEqUnit.eq r1.unit program.Unit.Prime
  let i ← if b
          then ok r
          else ok (alloc.vec.Vec.len plan.regions)
  draw.numbers.copies_loop { start := r, «end» := i } plan.regions r
    (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::draw::numbers::prime_parts]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.prime_parts
  (plan : program.Plan) (wires : Slice Std.Usize) (unit : program.Unit)
  (own : Bool) :
  Result (alloc.vec.Vec (draw.Part Std.U64))
  := do
  match unit with
  | program.Unit.Word => ok (alloc.vec.Vec.new (draw.Part Std.U64))
  | program.Unit.String => ok (alloc.vec.Vec.new (draw.Part Std.U64))
  | program.Unit.Number _ => ok (alloc.vec.Vec.new (draw.Part Std.U64))
  | program.Unit.Up =>
    draw.parts core.marker.CopyU64 core.default.DefaultU64 plan wires true
      1#usize false
  | program.Unit.Prime =>
    draw.parts core.marker.CopyU64 core.default.DefaultU64 plan wires false
      1#usize own
  | program.Unit.Down =>
    draw.parts core.marker.CopyU64 core.default.DefaultU64 plan wires false
      1#usize own
  | program.Unit.Small =>
    let out ←
      draw.parts core.marker.CopyU64 core.default.DefaultU64 plan wires true
        1#usize false
    alloc.vec.Vec.truncate Global out 1#usize
  | program.Unit.Short => ok (alloc.vec.Vec.new (draw.Part Std.U64))
  | program.Unit.Large => ok (alloc.vec.Vec.new (draw.Part Std.U64))

/-- [seed_engine::draw::numbers::residue_parts]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.residue_parts
  (plan : program.Plan) (wires : Slice Std.Usize) (unit : program.Unit) :
  Result (alloc.vec.Vec (draw.Part Std.U32))
  := do
  let b ← program.Unit.Insts.CoreCmpPartialEqUnit.eq unit program.Unit.Small
  if b
  then
    let out ←
      draw.parts core.marker.CopyU32 core.default.DefaultU32 plan wires true
        1#usize false
    let (_, out1) ← alloc.vec.Vec.swap_remove Global out 0#usize
    ok out1
  else ok (alloc.vec.Vec.new (draw.Part Std.U32))

/-- [seed_engine::draw::numbers::weights]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.weights_loop.body
  (keys1 : keys.Keys) (regions : Slice program.Region)
  (these : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec draw.numbers.Weights) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.numbers.Weights)) (alloc.vec.Vec draw.numbers.Weights))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize these i
    let r ← Slice.index_usize regions i1
    let w ← draw.numbers.Weights.new keys1 r.slot
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, out1))

/-- [seed_engine::draw::numbers::weights]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.weights_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (regions : Slice program.Region) (these : Slice Std.Usize)
  (out : alloc.vec.Vec draw.numbers.Weights) :
  Result (alloc.vec.Vec draw.numbers.Weights)
  := do
  loop
    (fun (iter1, out1) => draw.numbers.weights_loop.body keys1 regions these
      iter1 out1)
    (iter, out)

/-- [seed_engine::draw::numbers::weights]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.weights
  (keys1 : keys.Keys) (regions : Slice program.Region)
  (these : Slice Std.Usize) :
  Result (alloc.vec.Vec draw.numbers.Weights)
  := do
  let i := Slice.len these
  draw.numbers.weights_loop { start := 0#usize, «end» := i } keys1 regions
    these (alloc.vec.Vec.new draw.numbers.Weights)

/-- [seed_engine::draw::numbers::ring_parts]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.ring_parts_loop.body
  (plan : program.Plan) (wires : Slice (alloc.vec.Vec Std.Usize))
  (these : Slice Std.Usize) (second : Bool) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (draw.Part Std.U64)))) (alloc.vec.Vec (alloc.vec.Vec
    (draw.Part Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize these i
    let v ← Slice.index_usize wires i1
    let s := alloc.vec.Vec.deref v
    let v1 ←
      draw.parts core.marker.CopyU64 core.default.DefaultU64 plan s second m
        false
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [seed_engine::draw::numbers::ring_parts]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.ring_parts_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (wires : Slice (alloc.vec.Vec Std.Usize)) (these : Slice Std.Usize)
  (second : Bool) (m : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  := do
  loop
    (fun (iter1, out1) => draw.numbers.ring_parts_loop.body plan wires these
      second m iter1 out1)
    (iter, out)

/-- [seed_engine::draw::numbers::ring_parts]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.ring_parts
  (plan : program.Plan) (wires : Slice (alloc.vec.Vec Std.Usize))
  (these : Slice Std.Usize) (second : Bool) (m : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  := do
  let i := Slice.len these
  draw.numbers.ring_parts_loop { start := 0#usize, «end» := i } plan wires
    these second m (alloc.vec.Vec.new (alloc.vec.Vec (draw.Part Std.U64)))

/-- [seed_engine::draw::numbers::task]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.task
  (keys1 : keys.Keys) (plan : program.Plan) (r : Std.Usize)
  (wires : Slice (alloc.vec.Vec Std.Usize)) (own : Bool) :
  Result draw.numbers.Task
  := do
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      plan.regions r
  let all ← draw.numbers.copies plan r
  let s ← keys.Terms.small keys1.terms
  let s1 := alloc.vec.Vec.deref plan.regions
  let s2 := alloc.vec.Vec.deref all
  let weights ← draw.numbers.weights keys1 s1 s2
  let s3 := alloc.vec.Vec.deref all
  let b ← program.Unit.Insts.CoreCmpPartialEqUnit.eq r1.unit program.Unit.Down
  let rings ← draw.numbers.ring_parts plan wires s3 b s.m
  let v ← Slice.index_usize wires r
  let s4 := alloc.vec.Vec.deref v
  let primes ← draw.numbers.prime_parts plan s4 r1.unit own
  let v1 ← Slice.index_usize wires r
  let s5 := alloc.vec.Vec.deref v1
  let residues ← draw.numbers.residue_parts plan s5 r1.unit
  let r2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      plan.regions r
  let v2 ← draw.numbers.held keys1 r2
  let p ← draw.numbers.Primes.new keys1
  let i := alloc.vec.Vec.len all
  let i1 ← i + 1#usize
  let v3 ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
  ok
    {
      seeds := { held := v2, primes := p, first := 0#usize },
      weights,
      wires := { rings, primes, residues, next := v3 }
    }

/-- [seed_engine::draw::numbers::width]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.width
  (plan : program.Plan) (unit : program.Unit) : Result Std.Usize := do
  let b ← program.Unit.Insts.CoreCmpPartialEqUnit.eq unit program.Unit.Small
  let held ← if b
             then ok 17#usize
             else program.Plan.held plan 1#usize
  let least ←
    if held > 32#usize
    then ok 8#usize
    else
      do
      let i ← lift (UScalar.cast_fromBool .Usize (held > 16#usize))
      let i1 ← 2#usize * i
      2#usize + i1
  let i ← program.Unit.bytes unit 1#usize
  core.cmp.Ord.max.trait_default core.cmp.OrdUsize i least

/-- [seed_engine::draw::numbers::keep_numbers]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.keep_numbers_loop.body
  (plan : program.Plan) (parts : alloc.vec.Vec (draw.Part Std.U64))
  (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (draw.Part Std.U64)) × store.Store)
    store.Store)
  := do
  let (o, parts1) ← alloc.vec.Vec.pop Global parts
  match o with
  | none => ok (done store1)
  | some p =>
    let d ← draw.numbers.of_numbers plan p.wire p.points
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    let v := index_mut_back d
    ok (cont (parts1, { store1 with points := v }))

/-- [seed_engine::draw::numbers::keep_numbers]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.keep_numbers_loop
  (parts : alloc.vec.Vec (draw.Part Std.U64)) (plan : program.Plan)
  (store1 : store.Store) :
  Result store.Store
  := do
  loop
    (fun (parts1, store2) => draw.numbers.keep_numbers_loop.body plan parts1
      store2)
    (parts, store1)

/-- [seed_engine::draw::numbers::keep_numbers]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[reducible]
def _root_.seed_engine.draw.numbers.keep_numbers
  (plan : program.Plan) (parts : alloc.vec.Vec (draw.Part Std.U64))
  (store1 : store.Store) :
  Result store.Store
  := do
  draw.numbers.keep_numbers_loop parts plan store1

/-- [seed_engine::draw::numbers::keep_rings]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.keep_rings_loop.body
  (plan : program.Plan)
  (rings : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64))) ×
    store.Store) store.Store)
  := do
  let (o, rings1) ← alloc.vec.Vec.pop Global rings
  match o with
  | none => ok (done store1)
  | some all =>
    let store2 ← draw.numbers.keep_numbers plan all store1
    ok (cont (rings1, store2))

/-- [seed_engine::draw::numbers::keep_rings]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.keep_rings_loop
  (rings : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  (plan : program.Plan) (store1 : store.Store) :
  Result store.Store
  := do
  loop
    (fun (rings1, store2) => draw.numbers.keep_rings_loop.body plan rings1
      store2)
    (rings, store1)

/-- [seed_engine::draw::numbers::keep_rings]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[reducible]
def _root_.seed_engine.draw.numbers.keep_rings
  (plan : program.Plan)
  (rings : alloc.vec.Vec (alloc.vec.Vec (draw.Part Std.U64)))
  (store1 : store.Store) :
  Result store.Store
  := do
  draw.numbers.keep_rings_loop rings plan store1

/-- [seed_engine::draw::of_primes]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.of_primes
  (ring : program.Ring) (all : alloc.vec.Vec Std.U64) : Result store.Data := do
  let b ←
    core.cmp.PartialEq.ne.trait_default program.Ring.Insts.CoreCmpPartialEqRing
      ring program.Ring.Six
  if b
  then ok (store.Data.Wide all)
  else
    let s := alloc.vec.Vec.deref all
    let out ← prime.elements s
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) all
    ok (store.Data.Six out)

/-- [seed_engine::draw::numbers::keep_primes]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.keep_primes_loop.body
  (plan : program.Plan) (parts : alloc.vec.Vec (draw.Part Std.U64))
  (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (draw.Part Std.U64)) × store.Store)
    store.Store)
  := do
  let (o, parts1) ← alloc.vec.Vec.pop Global parts
  match o with
  | none => ok (done store1)
  | some p =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes p.wire
    let d ← draw.of_primes n.ring p.points
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    let b ← alloc.vec.Vec.is_empty Global p.values
    if b
    then
      let v := index_mut_back d
      ok (cont (parts1, { store1 with points := v }))
    else
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) plan.nodes p.wire
      let d1 ← draw.of_primes n1.ring p.values
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store1.values p.wire
      let v := index_mut_back1 d1
      let v1 := index_mut_back d
      ok (cont (parts1, { store1 with points := v1, values := v }))

/-- [seed_engine::draw::numbers::keep_primes]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.keep_primes_loop
  (parts : alloc.vec.Vec (draw.Part Std.U64)) (plan : program.Plan)
  (store1 : store.Store) :
  Result store.Store
  := do
  loop
    (fun (parts1, store2) => draw.numbers.keep_primes_loop.body plan parts1
      store2)
    (parts, store1)

/-- [seed_engine::draw::numbers::keep_primes]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[reducible]
def _root_.seed_engine.draw.numbers.keep_primes
  (plan : program.Plan) (parts : alloc.vec.Vec (draw.Part Std.U64))
  (store1 : store.Store) :
  Result store.Store
  := do
  draw.numbers.keep_primes_loop parts plan store1

/-- [seed_engine::draw::numbers::keep_small]: loop body 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.numbers.keep_small_loop.body
  (parts : alloc.vec.Vec (draw.Part Std.U32)) (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (draw.Part Std.U32)) × store.Store)
    store.Store)
  := do
  let (o, parts1) ← alloc.vec.Vec.pop Global parts
  match o with
  | none => ok (done store1)
  | some p =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    let v := index_mut_back (store.Data.Residues p.points)
    ok (cont (parts1, { store1 with points := v }))

/-- [seed_engine::draw::numbers::keep_small]: loop 0:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.numbers.keep_small_loop
  (parts : alloc.vec.Vec (draw.Part Std.U32)) (store1 : store.Store) :
  Result store.Store
  := do
  loop
    (fun (parts1, store2) => draw.numbers.keep_small_loop.body parts1 store2)
    (parts, store1)

/-- [seed_engine::draw::numbers::keep_small]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
@[reducible]
def _root_.seed_engine.draw.numbers.keep_small
  (parts : alloc.vec.Vec (draw.Part Std.U32)) (store1 : store.Store) :
  Result store.Store
  := do
  draw.numbers.keep_small_loop parts store1

/-- [seed_engine::draw::knows]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.knows
  (keys1 : keys.Keys) (region : program.Region) : Result Bool := do
  match region.family with
  | program.Family.All => ok false
  | program.Family.Known owner _ => ok (owner = keys1.me)
  | program.Family.One u =>
    let i ← u >>> keys1.me
    let i1 ← lift (i &&& 1#u32)
    ok (i1 = 0#u32)

/-- [seed_engine::draw::numbers::draw]:
    Source: 'seed-engine/src/draw/numbers.rs' -/
def _root_.seed_engine.draw.numbers.draw
  (keys1 : keys.Keys) (plan : program.Plan)
  (p : (Std.Usize × (Slice (alloc.vec.Vec Std.Usize))))
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (store1 : store.Store) :
  Result (long.Reader × store.Store)
  := do
  let (r, wires) := p
  let region ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      plan.regions r
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      plan.regions r
  let own ← draw.knows keys1 r1
  let task ← draw.numbers.task keys1 plan r wires own
  let i ← draw.numbers.width plan region.unit
  let (task1, reader1) ←
    draw.numbers.Task.fill task keys1 region streams reader i own
  let store2 ← draw.numbers.keep_rings plan task1.wires.rings store1
  let store3 ← draw.numbers.keep_primes plan task1.wires.primes store2
  let store4 ← draw.numbers.keep_small task1.wires.residues store3
  ok (reader1, store4)

/-- [seed_engine::draw::short::BLOCKS]
    Source: 'seed-engine/src/draw/short.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.short.BLOCKS : Std.Usize := 256#usize

/-- [seed_engine::draw::short::WORDS]
    Source: 'seed-engine/src/draw/short.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.short.WORDS : Result Std.Usize := 1#usize <<< 18#i32

/-- [seed_engine::draw::short::SPAN]
    Source: 'seed-engine/src/draw/short.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.short.SPAN : Result Std.Usize := 1#usize <<< 14#i32

/-- [seed_engine::draw::short::regions]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.regions_loop.body
  (v : alloc.vec.Vec program.Region) (these : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) (words : Std.Usize) (first : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize × Std.Usize × Std.Usize × Bool) ((alloc.vec.Vec
    Std.Usize) × Std.Usize × Std.Usize × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «from», «to», words, first))
  | some r =>
    let region ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v r
    let b ← Slice.index_usize these r
    if b
    then
      if region.len > 0#usize
      then
        let (u, b1) ←
          match region.unit with
          | program.Unit.Word => ok (program.Unit.Word, true)
          | program.Unit.String => ok (program.Unit.String, true)
          | program.Unit.Number _ => ok (region.unit, false)
          | program.Unit.Up => ok (program.Unit.Up, false)
          | program.Unit.Prime => ok (program.Unit.Prime, true)
          | program.Unit.Down => ok (program.Unit.Down, false)
          | program.Unit.Small => ok (program.Unit.Small, false)
          | program.Unit.Short => ok (program.Unit.Short, false)
          | program.Unit.Large => ok (program.Unit.Large, false)
        if b1
        then
          let out1 ← alloc.vec.Vec.push out r
          let from1 ←
            core.cmp.Ord.min.trait_default core.cmp.OrdUsize «from»
              region.start
          let i ← program.Unit.blocks u region.len
          let i1 ← region.start + i
          let to1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize «to» i1
          let b2 ←
            program.Unit.Insts.CoreCmpPartialEqUnit.eq u program.Unit.Word
          let i2 ← lift (UScalar.cast_fromBool .Usize b2)
          let i3 ← i2 * region.len
          let words1 ← words + i3
          let b3 ←
            core.cmp.PartialEq.ne.trait_default
              program.Unit.Insts.CoreCmpPartialEqUnit u program.Unit.String
          ok (cont (iter1, out1, from1, to1, words1, first && (b3 ||
            (region.slot = 0#usize))))
        else ok (cont (iter1, out, «from», «to», words, first))
      else ok (cont (iter1, out, «from», «to», words, first))
    else ok (cont (iter1, out, «from», «to», words, first))

/-- [seed_engine::draw::short::regions]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.regions_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (these : Slice Bool) (out : alloc.vec.Vec Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) (words : Std.Usize) (first : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, out1, from1, to1, words1, first1) =>
      draw.short.regions_loop.body v these iter1 out1 from1 to1 words1 first1)
    (iter, out, «from», «to», words, first)

/-- [seed_engine::draw::short::regions]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.regions
  (plan : program.Plan) (these : Slice Bool) :
  Result (Option ((alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize))
  := do
  let i := alloc.vec.Vec.len plan.regions
  let (out, «from», «to», words, first) ←
    draw.short.regions_loop { start := 0#usize, «end» := i } plan.regions these
      (alloc.vec.Vec.new Std.Usize) core.num.Usize.MAX 0#usize 0#usize true
  let short : Bool ←
    if first
    then
      let i1 := alloc.vec.Vec.len out
      if i1 > 1#usize
      then
        do
        let i2 ← «to» - «from»
        if i2 <= draw.short.BLOCKS
        then
          let s ← keys.Terms.small plan.terms
          let i3 ← words <<< s.m
          let i4 ← draw.short.WORDS
          ok (i3 <= i4)
        else ok false
      else ok false
    else ok false
  if short
  then ok (some (out, «from», «to»))
  else ok none

/-- [seed_engine::draw::short::{impl seed_engine::ext::Sink for seed_engine::draw::short::Held}::take]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.Held.Insts.Seed_engineExtSink.take_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← lanes.word bytes i
    let s ← Slice.update «to» i i1
    ok (cont (iter1, s))

/-- [seed_engine::draw::short::{impl seed_engine::ext::Sink for seed_engine::draw::short::Held}::take]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.Held.Insts.Seed_engineExtSink.take_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) =>
      draw.short.Held.Insts.Seed_engineExtSink.take_loop.body bytes iter1 to1)
    (iter, «to»)

/-- [seed_engine::draw::short::{impl seed_engine::ext::Sink for seed_engine::draw::short::Held}::take]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.Held.Insts.Seed_engineExtSink.take
  (self : draw.short.Held) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result draw.short.Held
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self
  let i ← 2#usize * «at»
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) v { start := i }
  let i1 := Slice.len bytes
  let i2 ← i1 / 8#usize
  let («to», index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := i2 }
  let i3 := Slice.len «to»
  let to1 ←
    draw.short.Held.Insts.Seed_engineExtSink.take_loop
      { start := 0#usize, «end» := i3 } bytes «to»
  let s1 := index_mut_back1 to1
  let v1 := index_mut_back s1
  let z := deref_mut_back v1
  ok z

/-- Trait implementation: [seed_engine::draw::short::{impl seed_engine::ext::Sink for seed_engine::draw::short::Held}]
    Source: 'seed-engine/src/draw/short.rs' -/
@[reducible]
def _root_.seed_engine.draw.short.Held.Insts.Seed_engineExtSink : ext.Sink draw.short.Held := {
  take := draw.short.Held.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::draw::short::split]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.split_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.U32) ((Slice Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, «over»))
  | some i =>
    let i1 ← Slice.index_usize words i
    let i2 ← lift (UScalar.cast .U32 i1)
    let low ← lift (i2 &&& 8388607#u32)
    let i3 ← Slice.index_usize words i
    let i4 ← i3 >>> 32#i32
    let i5 ← lift (UScalar.cast .U32 i4)
    let high ← lift (i5 &&& 8388607#u32)
    let i6 ← 2#usize * i
    let x1 ← Slice.update x i6 low
    let i7 ← 2#usize * i
    let i8 ← i7 + 1#usize
    let s ← Slice.update x1 i8 high
    let i9 ← mldsa.ring.Q - 1#u32
    let i10 ← lift (core.num.U32.wrapping_sub i9 low)
    let i11 ← mldsa.ring.Q - 1#u32
    let i12 ← lift (core.num.U32.wrapping_sub i11 high)
    let i13 ← lift (i10 ||| i12)
    let over1 ← lift («over» ||| i13)
    ok (cont (iter1, s, over1))

/-- [seed_engine::draw::short::split]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.split_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (x : Slice Std.U32) («over» : Std.U32) :
  Result ((Slice Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, x1, over1) => draw.short.split_loop.body words iter1 x1 over1)
    (iter, x, «over»)

/-- [seed_engine::draw::short::split]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.split
  (x : Slice Std.U32) (words : Slice Std.U64) :
  Result (Bool × (Slice Std.U32))
  := do
  let i := Slice.len words
  let i1 ← 2#usize * i
  let (x1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) x { «end» := i1 }
  let i2 := Slice.len words
  let (x2, «over») ←
    draw.short.split_loop { start := 0#usize, «end» := i2 } words x1 0#u32
  let i3 ← «over» >>> 31#i32
  let i4 ← ct.open core.marker.CopyU32 i3
  let x3 := index_mut_back x2
  ok (decide (i4 = 1#u32), x3)

/-- [seed_engine::draw::short::mend]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.mend_loop.body
  (long1 : keys.Long) (key : Array Std.U8 64#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let b ← ct.open core.core.marker.CopyBool (i1 >= mldsa.ring.Q)
    if b
    then
      let i2 ← «at» + i
      let i3 ← long.spare long1 key i2 false
      let s ← Slice.update x i i3
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [seed_engine::draw::short::mend]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.mend_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (long1 : keys.Long) (key : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => draw.short.mend_loop.body long1 key «at» iter1 x1)
    (iter, x)

/-- [seed_engine::draw::short::mend]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.mend
  (x : Slice Std.U32) (long1 : keys.Long) (key : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  draw.short.mend_loop { start := 0#usize, «end» := i } x long1 key «at»

/-- [seed_engine::draw::short::add_weighed]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.add_weighed_loop.body
  (x : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (UScalar.cast .U64 weight)
    let i5 ← lift (core.num.U64.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U64.wrapping_add i1 i5)
    let s ← Slice.update sums i i6
    ok (cont (iter1, s))

/-- [seed_engine::draw::short::add_weighed]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.add_weighed_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => draw.short.add_weighed_loop.body x weight iter1
      sums1)
    (iter, sums)

/-- [seed_engine::draw::short::add_weighed]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.add_weighed
  (sums : Slice Std.U64) (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  draw.short.add_weighed_loop { start := 0#usize, «end» := i } sums x weight

/-- [seed_engine::draw::short::add_strings]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.add_strings
  (sums : draw.short.Sums) (words : Slice Std.U64) (x : Slice Std.U32)
  (weight : Std.U32) (long1 : keys.Long) (key : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (draw.short.Sums × (Slice Std.U32))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sums.narrow
  let i := alloc.vec.Vec.len v
  let len ← i / 2#usize
  let (b, x1) ← draw.short.split x words
  let x2 ←
    if b
    then
      do
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) x1
          { «end» := len }
      let s1 ← draw.short.mend s long1 key «at»
      ok (index_mut_back s1)
    else ok x1
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sums.narrow
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) v1 { «end» := len }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x2 { «end» := len }
  let s2 ← draw.short.add_weighed s s1 weight
  let v2 := index_mut_back s2
  let z := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) v3 { start := len }
  let i1 ← lift (UScalar.cast_fromBool .Usize sums.own)
  let i2 ← i1 * len
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x2 { «end» := i2 }
  let s5 ← draw.short.add_weighed s3 s4 1#u32
  let v4 := index_mut_back1 s5
  let z1 := deref_mut_back1 v4
  ok ({ sums with narrow := z1 }, x2)

/-- [seed_engine::draw::short::add_words]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.add_words_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some w =>
    let i ← Slice.index_usize words w
    let i1 ← Slice.index_usize into w
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update into w i2
    ok (cont (iter1, s))

/-- [seed_engine::draw::short::add_words]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.add_words_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  (words : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => draw.short.add_words_loop.body words iter1 into1)
    (iter, into)

/-- [seed_engine::draw::short::add_words]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.add_words
  (into : Slice Std.U64) (words : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len words
  draw.short.add_words_loop { start := 0#usize, «end» := i } into words

/-- [seed_engine::draw::short::table_e]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.table_e_loop.body
  (product : Slice (Array Std.U8 256#usize)) (factors : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) out i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← core.num.Usize.trailing_zeros set
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← Slice.index_usize factors i5
    let i7 ← lift (UScalar.cast .Usize i6)
    let a ← Slice.index_usize product i3
    let i8 ← Array.index_usize a i7
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out set
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [seed_engine::draw::short::table_e]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.table_e_loop
  (iter : core.ops.range.Range Std.Usize)
  (product : Slice (Array Std.U8 256#usize)) (factors : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => draw.short.table_e_loop.body product factors iter1
      out1)
    (iter, out)

/-- [seed_engine::draw::short::table_e]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.table_e
  (product : Slice (Array Std.U8 256#usize)) (factors : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len factors
  let i1 ← 1#usize <<< i
  let out ← alloc.vec.from_elem core.clone.CloneU8 1#u8 i1
  let i2 := alloc.vec.Vec.len out
  draw.short.table_e_loop { start := 1#usize, «end» := i2 } product factors out

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop body 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.Weights.new_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.U8) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (product : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some b =>
    let i2 ← lift (UScalar.cast .U8 a)
    let i3 ← lift (UScalar.cast .U8 b)
    let i4 ← small.Small.mul { m := i, low := i1 } i2 i3
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) product a
    let a2 ← Array.update a1 b i4
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.Weights.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (product : alloc.vec.Vec (Array Std.U8 256#usize)) (a : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, product1) => draw.short.Weights.new_loop0_loop0.body i i1 a
      iter1 product1)
    (iter, product)

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.Weights.new_loop0.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (product : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some a =>
    let i2 ← 1#usize <<< i
    let product1 ←
      draw.short.Weights.new_loop0_loop0 { start := 0#usize, «end» := i2 } i i1
        product a
    ok (cont (iter1, product1))

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.Weights.new_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (product : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, product1) => draw.short.Weights.new_loop0.body i i1 iter1
      product1)
    (iter, product)

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop body 3:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.Weights.new_loop1_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8)
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ratios : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ratios)
  | some u =>
    let i6 ← 1#u32 <<< u
    let i7 ←
      keys.Terms.slot { n := i, f := i1, holders := a, long := l, slots := i2 }
        s
    let i8 ← small.Small.phi_at { m := i4, low := i5 } i6 i3 i7
    let ratios1 ← alloc.vec.Vec.push ratios i8
    ok (cont (iter1, ratios1))

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop 3:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.Weights.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U8) (s : Std.Usize)
  (ratios : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, ratios1) => draw.short.Weights.new_loop1_loop0.body i i1 a l
      i2 i3 i4 i5 s iter1 ratios1)
    (iter, ratios)

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop body 2:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.Weights.new_loop1.body
  (keys1 : keys.Keys) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U8) (half : Std.Usize)
  (product : alloc.vec.Vec (Array Std.U8 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (low : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (high : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some s =>
    let ratios ←
      draw.short.Weights.new_loop1_loop0
        { start := 0#usize, «end» := keys1.terms.n } i i1 a l i2 i3 i4 i5 s
        (alloc.vec.Vec.new Std.U8)
    let s1 := alloc.vec.Vec.deref product
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        ratios { «end» := half }
    let v ← draw.short.table_e s1 s2
    let low1 ← alloc.vec.Vec.push low v
    let s3 := alloc.vec.Vec.deref product
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) ratios { start := half }
    let v1 ← draw.short.table_e s3 s4
    let high1 ← alloc.vec.Vec.push high v1
    ok (cont (iter1, low1, high1))

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop 2:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.Weights.new_loop1
  (keys1 : keys.Keys) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8) (half : Std.Usize)
  (product : alloc.vec.Vec (Array Std.U8 256#usize))
  (low : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (high : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, low1, high1) => draw.short.Weights.new_loop1.body keys1 i i1 a
      l i2 i3 i4 i5 half product iter1 low1 high1)
    (iter, low, high)

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop body 4:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.Weights.new_loop2.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some u =>
    let i1 ← 1#u32 <<< u
    let i2 ← fq.phi_at i1 i 0#usize
    let factors1 ← alloc.vec.Vec.push factors i2
    ok (cont (iter1, factors1))

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]: loop 4:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.Weights.new_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (factors : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, factors1) => draw.short.Weights.new_loop2.body i iter1
      factors1)
    (iter, factors)

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::new]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.Weights.new
  (keys1 : keys.Keys) : Result draw.short.Weights := do
  let e ← keys.Terms.small keys1.terms
  let half ← keys1.terms.n / 2#usize
  let a := Array.repeat 256#usize 0#u8
  let i ← 1#usize <<< e.m
  let product ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8) a
      i
  let i1 ← 1#usize <<< e.m
  let product1 ←
    draw.short.Weights.new_loop0 { start := 0#usize, «end» := i1 } e.m 
      e.low product
  let (low, high) ←
    draw.short.Weights.new_loop1 keys1
      { start := 0#usize, «end» := keys1.terms.slots } keys1.terms.n
      keys1.terms.f keys1.terms.holders keys1.terms.long keys1.terms.slots
      keys1.me e.m e.low half product1 (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U8)) (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  let factors ←
    draw.short.Weights.new_loop2 { start := 0#usize, «end» := keys1.terms.n }
      keys1.me (alloc.vec.Vec.new Std.U32)
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      factors { «end» := half }
  let v ← draw.short.table_q s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) factors { start := half }
  let v1 ← draw.short.table_q s1
  ok { half, product := product1, low, high, first := v, second := v1 }

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::small]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.Weights.small
  (self : draw.short.Weights) (set : Std.U32) (slot : Std.Usize) :
  Result Std.Usize
  := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let low ← lift (i &&& i2)
  let i3 ← lift (UScalar.cast .Usize set)
  let high ← i3 >>> self.half
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.low slot
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v low
  let i5 ← lift (UScalar.cast .Usize i4)
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      256#usize)) self.product i5
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.high slot
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 high
  let i7 ← lift (UScalar.cast .Usize i6)
  let i8 ← Array.index_usize a i7
  ok (UScalar.cast .Usize i8)

/-- [seed_engine::draw::short::{seed_engine::draw::short::Weights}::residue]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.Weights.residue
  (self : draw.short.Weights) (set : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let low ← lift (i &&& i2)
  let i3 ← lift (UScalar.cast .Usize set)
  let high ← i3 >>> self.half
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.first low
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.second high
  mldsa.ring.mul i4 i5

/-- [seed_engine::draw::short::room]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.room
  (keys1 : keys.Keys) (region : program.Region) : Result draw.short.Sums := do
  let (keys2, u, i, i1) ←
    match region.unit with
    | program.Unit.Word =>
      do
      let s ← keys.Terms.small keys1.terms
      let i2 ← region.len <<< s.m
      ok (keys1, program.Unit.Word, i2, 0#usize)
    | program.Unit.String =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, program.Unit.String, i2, 0#usize)
    | program.Unit.Number _ =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, region.unit, 0#usize, i2)
    | program.Unit.Up =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, program.Unit.Up, 0#usize, i2)
    | program.Unit.Prime =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, program.Unit.Prime, 0#usize, i2)
    | program.Unit.Down =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, program.Unit.Down, 0#usize, i2)
    | program.Unit.Small =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, program.Unit.Small, 0#usize, i2)
    | program.Unit.Short =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, program.Unit.Short, 0#usize, i2)
    | program.Unit.Large =>
      do
      let i2 ← 2#usize * region.len
      ok (keys1, program.Unit.Large, 0#usize, i2)
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let narrow ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i1
  let wide ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)) v1
  let b ← draw.knows keys2 { region with unit := u }
  ok { narrow, wide, own := b }

/-- [seed_engine::draw::reduce]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.reduce (x : Std.U64) : Result Std.U32 := do
  let i ← x >>> 32#i32
  let i1 ← mldsa.ring.reduce i
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← lift (core.num.U64.wrapping_mul i2 4193792#u64)
  let i4 ← lift (UScalar.cast .U32 x)
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← lift (core.num.U64.wrapping_add i3 i5)
  mldsa.ring.reduce i6

/-- [seed_engine::draw::short::lower]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.lower_loop0.body
  (iter : core.ops.range.Range Std.Usize) (sum : draw.short.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.short.Sums)
    draw.short.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some w =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sum.narrow
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v w
    let i1 ← draw.reduce i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sum.narrow
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 w
    let i2 ← lift (UScalar.cast .U64 i1)
    let v2 := index_mut_back i2
    let z := deref_mut_back v2
    ok (cont (iter1, { sum with narrow := z }))

/-- [seed_engine::draw::short::lower]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.lower_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : draw.short.Sums) :
  Result draw.short.Sums
  := do
  loop
    (fun (iter1, sum1) => draw.short.lower_loop0.body iter1 sum1)
    (iter, sum)

/-- [seed_engine::draw::short::lower]: loop body 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.lower_loop1.body
  (iter : core.ops.range.Range Std.Usize) (sum : draw.short.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.short.Sums)
    draw.short.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some w =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) sum.wide
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v w
    let i1 ← draw.numbers.reduce i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) sum.wide
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v1 w
    let i2 ← lift (UScalar.cast .U128 i1)
    let v2 := index_mut_back i2
    let z := deref_mut_back v2
    ok (cont (iter1, { sum with wide := z }))

/-- [seed_engine::draw::short::lower]: loop 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.lower_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : draw.short.Sums) :
  Result draw.short.Sums
  := do
  loop
    (fun (iter1, sum1) => draw.short.lower_loop1.body iter1 sum1)
    (iter, sum)

/-- [seed_engine::draw::short::lower]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.lower
  (region : program.Region) (sum : draw.short.Sums) :
  Result draw.short.Sums
  := do
  let b ←
    program.Unit.Insts.CoreCmpPartialEqUnit.eq region.unit program.Unit.String
  if b
  then draw.short.lower_loop0 { start := 0#usize, «end» := region.len } sum
  else
    let b1 ←
      program.Unit.Insts.CoreCmpPartialEqUnit.eq region.unit program.Unit.Prime
    if b1
    then draw.short.lower_loop1 { start := 0#usize, «end» := region.len } sum
    else ok sum

/-- [seed_engine::draw::short::join]: loop body 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.join_loop0_loop0.body
  (narrow : Slice Std.U64) (m : Std.Usize) (len : Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some c =>
    let i ← 1#usize <<< m
    let i1 ← lift (a ||| i)
    let i2 ← i1 >>> c
    let i3 ← lift (i2 &&& 1#usize)
    if i3 = 1#usize
    then
      let i4 ← c * len
      let i5 ← c + 1#usize
      let i6 ← i5 * len
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) run1
          { start := i4, «end» := i6 }
      let i7 ← a * len
      let i8 ← a + 1#usize
      let i9 ← i8 * len
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) narrow
          { start := i7, «end» := i9 }
      let s2 ← draw.short.add_words s s1
      let run2 := index_mut_back s2
      ok (cont (iter1, run2))
    else ok (cont (iter1, run1))

/-- [seed_engine::draw::short::join]: loop 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.join_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U64)
  (narrow : Slice Std.U64) (m : Std.Usize) (len : Std.Usize) (a : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, run2) => draw.short.join_loop0_loop0.body narrow m len a iter1
      run2)
    (iter, run1)

/-- [seed_engine::draw::short::join]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.join_loop0.body
  (narrow : Slice Std.U64) (m : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some a =>
    let i ← m + 1#usize
    let run2 ←
      draw.short.join_loop0_loop0 { start := 0#usize, «end» := i } run1 narrow
        m len a
    ok (cont (iter1, run2))

/-- [seed_engine::draw::short::join]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.join_loop0
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U64)
  (narrow : Slice Std.U64) (m : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, run2) => draw.short.join_loop0.body narrow m len iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::short::join]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.join
  (run1 : Slice Std.U64) (narrow : Slice Std.U64) (m : Std.Usize)
  (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len narrow
  let i1 ← i / len
  draw.short.join_loop0 { start := 0#usize, «end» := i1 } run1 narrow m len

/-- [seed_engine::draw::of_words]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.of_words_loop0.body
  (count : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let i ← count % 64#usize
    let i1 ← 1#u64 <<< i
    let i2 ← i1 - 1#u64
    let i3 ← c + 1#usize
    let i4 ← i3 * len
    let i5 ← i4 - 1#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        all i5
    let i7 ← lift (i6 &&& i2)
    let all1 := index_mut_back i7
    ok (cont (iter1, all1))

/-- [seed_engine::draw::of_words]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.of_words_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (all : alloc.vec.Vec Std.U64) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => draw.of_words_loop0.body count len iter1 all1)
    (iter, all)

/-- [seed_engine::draw::of_words]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.of_words_loop1.body
  (z : Array k.K 8#usize) (all : alloc.vec.Vec Std.U64) (planes : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref all
    let i1 ← 4#usize * i
    let k1 ← k.pack z planes s len i1
    let out1 ← alloc.vec.Vec.push out k1
    ok (cont (iter1, out1))

/-- [seed_engine::draw::of_words]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.of_words_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Array k.K 8#usize)
  (all : alloc.vec.Vec Std.U64) (planes : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => draw.of_words_loop1.body z all planes len iter1 out1)
    (iter, out)

/-- [seed_engine::draw::of_words]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.of_words
  (z : Array k.K 8#usize) (ring : program.Ring) (count : Std.Usize)
  (all : alloc.vec.Vec Std.U64) (planes : Std.Usize) :
  Result store.Data
  := do
  let i := alloc.vec.Vec.len all
  let len ← i / planes
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  if b
  then
    let b1 ← core.num.Usize.is_multiple_of count 64#usize
    if b1
    then ok (store.Data.Words all)
    else
      let all1 ←
        draw.of_words_loop0 { start := 0#usize, «end» := planes } count all len
      ok (store.Data.Words all1)
  else
    let out := alloc.vec.Vec.with_capacity k.K count
    let out1 ←
      draw.of_words_loop1 { start := 0#usize, «end» := count } z all planes len
        out
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) all
    ok (store.Data.K out1)

/-- [seed_engine::draw::keep_words]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.keep_words_loop.body
  (v : alloc.vec.Vec program.Node) (e : small.Small) (z : Array k.K 8#usize)
  (parts : alloc.vec.Vec (draw.Part Std.U64)) (own : Bool)
  (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (draw.Part Std.U64)) × Bool ×
    store.Store) store.Store)
  := do
  let (o, parts1) ← alloc.vec.Vec.pop Global parts
  match o with
  | none => ok (done store1)
  | some p =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v p.wire
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v p.wire
    let d ← draw.of_words z n.ring n1.count p.points e.m
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    if own
    then
      let d1 ← draw.of_words z n.ring n1.count p.values 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store1.values p.wire
      let v1 := index_mut_back1 d1
      let v2 := index_mut_back d
      ok (cont (parts1, true, { store1 with points := v2, values := v1 }))
    else
      let v1 := index_mut_back d
      ok (cont (parts1, false, { store1 with points := v1 }))

/-- [seed_engine::draw::keep_words]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.keep_words_loop
  (parts : alloc.vec.Vec (draw.Part Std.U64)) (v : alloc.vec.Vec program.Node)
  (own : Bool) (store1 : store.Store) (e : small.Small) (z : Array k.K 8#usize)
  :
  Result store.Store
  := do
  loop
    (fun (parts1, own1, store2) => draw.keep_words_loop.body v e z parts1 own1
      store2)
    (parts, own, store1)

/-- [seed_engine::draw::keep_words]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.keep_words
  (plan : program.Plan) (parts : alloc.vec.Vec (draw.Part Std.U64))
  (own : Bool) (store1 : store.Store) :
  Result store.Store
  := do
  let e ← keys.Terms.small plan.terms
  let z ← k.K.powers e
  draw.keep_words_loop parts plan.nodes own store1 e z

/-- [seed_engine::draw::of_residues]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.of_residues_loop.body
  (all : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) out
        i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut f)
    let i1 ← fq.DEGREE * i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) all { start := i1 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s1
        { «end» := fq.DEGREE }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let a := to_slice_mut_back s3
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [seed_engine::draw::of_residues]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.of_residues_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => draw.of_residues_loop.body all iter1 out1)
    (iter, out)

/-- [seed_engine::draw::of_residues]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.of_residues
  (ring : program.Ring) (count : Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result store.Data
  := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Residue
  if b
  then ok (store.Data.Residues all)
  else
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
    if b1
    then ok (store.Data.Residues all)
    else
      let b2 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P26
      if b2
      then
        let s := alloc.vec.Vec.deref all
        let out ← fp.elements s
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) all
        ok (store.Data.P out)
      else
        let out ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO count
        let out1 ←
          draw.of_residues_loop { start := 0#usize, «end» := count } all out
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) all
        ok (store.Data.F out1)

/-- [seed_engine::draw::keep_residues]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.keep_residues_loop.body
  (plan : program.Plan) (parts : alloc.vec.Vec (draw.Part Std.U32))
  (own : Bool) (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (draw.Part Std.U32)) × Bool ×
    store.Store) store.Store)
  := do
  let (o, parts1) ← alloc.vec.Vec.pop Global parts
  match o with
  | none => ok (done store1)
  | some p =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes p.wire
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes p.wire
    let d ← draw.of_residues n.ring n1.count p.points
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    if own
    then
      let d1 ← draw.of_residues n.ring n1.count p.values
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store1.values p.wire
      let v := index_mut_back1 d1
      let v1 := index_mut_back d
      ok (cont (parts1, true, { store1 with points := v1, values := v }))
    else
      let v := index_mut_back d
      ok (cont (parts1, false, { store1 with points := v }))

/-- [seed_engine::draw::keep_residues]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.keep_residues_loop
  (parts : alloc.vec.Vec (draw.Part Std.U32)) (plan : program.Plan)
  (own : Bool) (store1 : store.Store) :
  Result store.Store
  := do
  loop
    (fun (parts1, own1, store2) => draw.keep_residues_loop.body plan parts1
      own1 store2)
    (parts, own, store1)

/-- [seed_engine::draw::keep_residues]:
    Source: 'seed-engine/src/draw.rs' -/
@[reducible]
def _root_.seed_engine.draw.keep_residues
  (plan : program.Plan) (parts : alloc.vec.Vec (draw.Part Std.U32))
  (own : Bool) (store1 : store.Store) :
  Result store.Store
  := do
  draw.keep_residues_loop parts plan own store1

/-- [seed_engine::draw::short::finish_primes]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.finish_primes_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (iter : core.ops.range.Range Std.Usize)
  (run1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some w =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) z
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v w
    let i1 ← draw.numbers.reduce i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) run1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 w
    let v2 := index_mut_back i1
    let run2 := deref_mut_back v2
    ok (cont (iter1, run2))

/-- [seed_engine::draw::short::finish_primes]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.finish_primes_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (run1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, run2) => draw.short.finish_primes_loop0.body z iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::short::finish_primes]: loop body 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.finish_primes_loop1.body
  (plan : program.Plan) (wires : alloc.vec.Vec (draw.Part Std.U64)) (b : Bool)
  (store1 : store.Store) :
  Result (ControlFlow ((alloc.vec.Vec (draw.Part Std.U64)) × Bool ×
    store.Store) store.Store)
  := do
  let (o, wires1) ← alloc.vec.Vec.pop Global wires
  match o with
  | none => ok (done store1)
  | some p =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes p.wire
    let d ← draw.of_primes n.ring p.points
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store1.points p.wire
    if b
    then
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) plan.nodes p.wire
      let d1 ← draw.of_primes n1.ring p.values
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store1.values p.wire
      let v := index_mut_back1 d1
      let v1 := index_mut_back d
      ok (cont (wires1, true, { store1 with points := v1, values := v }))
    else
      let v := index_mut_back d
      ok (cont (wires1, false, { store1 with points := v }))

/-- [seed_engine::draw::short::finish_primes]: loop 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.finish_primes_loop1
  (wires : alloc.vec.Vec (draw.Part Std.U64)) (plan : program.Plan) (b : Bool)
  (store1 : store.Store) :
  Result store.Store
  := do
  loop
    (fun (wires1, b1, store2) => draw.short.finish_primes_loop1.body plan
      wires1 b1 store2)
    (wires, b, store1)

/-- [seed_engine::draw::short::finish_primes]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.finish_primes
  (plan : program.Plan) (len : Std.Usize) (drawn : Slice Std.Usize)
  (sum : draw.short.Sums) (store1 : store.Store) :
  Result store.Store
  := do
  let i ← 2#usize * len
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let run1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let wires ←
    draw.parts core.marker.CopyU64 core.default.DefaultU64 plan drawn false
      1#usize sum.own
  let i1 ← 2#usize * len
  let run2 ←
    draw.short.finish_primes_loop0 { start := 0#usize, «end» := i1 } 
      sum.wide run1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut wires)
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) run2
  let s1 := alloc.vec.Vec.deref v1
  let (_, s2) ←
    draw.spread core.marker.CopyU64 s 0#usize s1 (1#usize, len) 0#usize len
  let wires1 := deref_mut_back s2
  draw.short.finish_primes_loop1 wires1 plan sum.own store1

/-- [seed_engine::draw::short::finish]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.finish_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (run1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some w =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v w
    let i1 ← draw.reduce i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) run1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 w
    let v2 := index_mut_back i1
    let run2 := deref_mut_back v2
    ok (cont (iter1, run2))

/-- [seed_engine::draw::short::finish]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.finish_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (run1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, run2) => draw.short.finish_loop.body z iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::short::finish]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.finish
  (plan : program.Plan) (region : program.Region) (drawn : Slice Std.Usize)
  (sum : draw.short.Sums) (store1 : store.Store) :
  Result store.Store
  := do
  let s ← keys.Terms.small plan.terms
  let b ←
    program.Unit.Insts.CoreCmpPartialEqUnit.eq region.unit program.Unit.String
  if b
  then
    let i ← 2#usize * region.len
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let run1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let wires ←
      draw.parts core.marker.CopyU32 core.default.DefaultU32 plan drawn false
        1#usize sum.own
    let i1 ← 2#usize * region.len
    let run2 ←
      draw.short.finish_loop { start := 0#usize, «end» := i1 } sum.narrow run1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut wires)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) run2
    let s2 := alloc.vec.Vec.deref v1
    let (_, s3) ←
      draw.spread core.marker.CopyU32 s1 0#usize s2 (1#usize, region.len)
        0#usize region.len
    let wires1 := deref_mut_back s3
    draw.keep_residues plan wires1 sum.own store1
  else
    let b1 ←
      program.Unit.Insts.CoreCmpPartialEqUnit.eq region.unit program.Unit.Word
    if b1
    then
      let i ← s.m + 1#usize
      let i1 ← i * region.len
      let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
      let run1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) run1
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) sum.narrow
      let s2 := alloc.vec.Vec.deref v2
      let s3 ← draw.short.join s1 s2 s.m region.len
      let wires ←
        draw.parts core.marker.CopyU64 core.default.DefaultU64 plan drawn false
          s.m sum.own
      let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut wires)
      let v3 := deref_mut_back1 s3
      let run2 := deref_mut_back v3
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) run2
      let s5 := alloc.vec.Vec.deref v4
      let (_, s6) ←
        draw.spread core.marker.CopyU64 s4 0#usize s5 (s.m, region.len) 0#usize
          region.len
      let wires1 := deref_mut_back2 s6
      draw.keep_words plan wires1 sum.own store1
    else draw.short.finish_primes plan region.len drawn sum store1

/-- [seed_engine::draw::short::primes]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.primes_loop.body
  (plan : program.Plan) (all : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (used : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done used)
  | some i =>
    let i1 ← Slice.index_usize all i
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions i1
    let b ←
      program.Unit.Insts.CoreCmpPartialEqUnit.eq r.unit program.Unit.Prime
    ok (cont (iter1, used || b))

/-- [seed_engine::draw::short::primes]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.primes_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (all : Slice Std.Usize) (used : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, used1) => draw.short.primes_loop.body plan all iter1 used1)
    (iter, used)

/-- [seed_engine::draw::short::primes]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.primes
  (keys1 : keys.Keys) (plan : program.Plan) (all : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len all
  let used ←
    draw.short.primes_loop { start := 0#usize, «end» := i } plan all false
  if used
  then
    let p ← draw.numbers.Primes.new keys1
    let s := alloc.vec.Vec.deref keys1.sets
    draw.numbers.Primes.all p s
  else ok (alloc.vec.Vec.new Std.U64)

/-- [seed_engine::draw::short::add_primes]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.add_primes
  (sum : draw.short.Sums) (words : Slice Std.U64) (weight : Std.U64)
  (keys1 : keys.Keys) (key : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result (draw.short.Sums × (Slice Std.U64))
  := do
  let words1 ← draw.numbers.mend keys1 key «at» words
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) sum.wide
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← draw.numbers.add_strings s words1 weight sum.own
  let v1 := deref_mut_back1 s1
  let z := deref_mut_back v1
  ok ({ sum with wide := z }, words1)

/-- [seed_engine::draw::short::draw]: loop body 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.draw_loop0.body
  (keys1 : keys.Keys) (plan : program.Plan) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec draw.short.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.short.Sums)) (program.Plan × (alloc.vec.Vec draw.short.Sums)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, sums))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions i1
    let s ← draw.short.room keys1 r
    let sums1 ← alloc.vec.Vec.push sums s
    ok (cont (iter1, sums1))

/-- [seed_engine::draw::short::draw]: loop 0:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (plan : program.Plan) (all : alloc.vec.Vec Std.Usize)
  (sums : alloc.vec.Vec draw.short.Sums) :
  Result (program.Plan × (alloc.vec.Vec draw.short.Sums))
  := do
  loop
    (fun (iter1, sums1) => draw.short.draw_loop0.body keys1 plan all iter1
      sums1)
    (iter, sums)

/-- [seed_engine::draw::short::draw]: loop body 2:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.draw_loop1_loop0.body
  («from» : Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (plan : program.Plan)
  (all : alloc.vec.Vec Std.Usize) (weights : draw.short.Weights)
  (primes : alloc.vec.Vec Std.U64) («at» : Std.Usize) (set : Std.U32)
  (key : Array Std.U8 64#usize) (residue : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec draw.short.Sums)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (held : draw.short.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.short.Sums) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    draw.short.Held) (keys.Terms × program.Plan × (alloc.vec.Vec
    draw.short.Sums) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    draw.short.Held))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (t, plan, sums, y, held))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i1
    let region ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions i2
    let i3 ← region.start - «from»
    let first ← 2#usize * i3
    let i4 ← program.Unit.bytes region.unit region.len
    let len ← core.num.Usize.div_ceil i4 8#usize
    let b ← program.Family.holds region.family set
    if b
    then
      let b1 ←
        program.Unit.Insts.CoreCmpPartialEqUnit.eq region.unit
          program.Unit.Word
      if b1
      then
        let i5 ← draw.short.Weights.small weights set region.slot
        let into ← i5 * len
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            draw.short.Sums) sums i1
        let (v5, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) s.narrow
        let i6 ← into + len
        let (s1, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U64) v5 { start := into, «end» := i6 }
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) held
        let i7 ← first + len
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U64) v6 { start := first, «end» := i7 }
        let s3 ← draw.short.add_words s1 s2
        let v7 := index_mut_back1 s3
        let z := deref_mut_back v7
        let sums1 := index_mut_back { s with narrow := z }
        ok (cont (iter1, sums1, y, held))
      else
        let b2 ←
          program.Unit.Insts.CoreCmpPartialEqUnit.eq region.unit
            program.Unit.String
        if b2
        then
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U64.Insts.ZeroizeDefaultIsZeroes)) held
          let i5 ← first + len
          let words ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U64) v5 { start := first, «end» := i5 }
          let (s, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              draw.short.Sums) sums i1
          let (v6, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) y
          let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v6)
          let i6 ← 4#usize * region.start
          let (s2, s3) ←
            draw.short.add_strings s words s1 residue t.long key i6
          let v7 := deref_mut_back1 s3
          let y1 := deref_mut_back v7
          let sums1 := index_mut_back s2
          ok (cont (iter1, sums1, y1, held))
        else
          let (s, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              draw.short.Sums) sums i1
          let (v5, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U64.Insts.ZeroizeDefaultIsZeroes)) held
          let i5 ← first + len
          let (s1, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U64) v5 { start := first, «end» := i5 }
          let i6 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
              primes «at»
          let i7 ← 4#usize * region.start
          let (s2, s3) ←
            draw.short.add_primes s s1 i6
              {
                terms := t,
                me := i,
                «name» := a,
                pairs := v,
                sets := v1,
                seeds := v2,
                crews := v3,
                covers := v4,
                tag := t1,
                origin := o,
                salt := a1,
                «seal» := o1
              } key i7
          let v6 := index_mut_back1 s3
          let z := deref_mut_back v6
          let sums1 := index_mut_back s2
          ok (cont (iter1, sums1, y, z))
    else ok (cont (iter1, sums, y, held))

/-- [seed_engine::draw::short::draw]: loop 2:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.draw_loop1_loop0
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (plan : program.Plan) (all : alloc.vec.Vec Std.Usize)
  (weights : draw.short.Weights) (primes : alloc.vec.Vec Std.U64)
  (sums : alloc.vec.Vec draw.short.Sums)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (held : draw.short.Held)
  («at» : Std.Usize) (set : Std.U32) (key : Array Std.U8 64#usize)
  (residue : Std.U32) :
  Result (keys.Terms × program.Plan × (alloc.vec.Vec draw.short.Sums) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × draw.short.Held)
  := do
  loop
    (fun (iter1, sums1, y1, held1) => draw.short.draw_loop1_loop0.body «from» t
      i a v v1 v2 v3 v4 t1 o a1 o1 plan all weights primes «at» set key residue
      iter1 sums1 y1 held1)
    (iter, sums, y, held)

/-- [seed_engine::draw::short::draw]: loop body 3:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.draw_loop1_loop1.body
  (plan : program.Plan) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec draw.short.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.short.Sums)) (program.Plan × (alloc.vec.Vec draw.short.Sums)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, sums))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        draw.short.Sums) sums i
    let s1 ← draw.short.lower r s
    let sums1 := index_mut_back s1
    ok (cont (iter1, sums1))

/-- [seed_engine::draw::short::draw]: loop 3:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.draw_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (all : alloc.vec.Vec Std.Usize) (sums : alloc.vec.Vec draw.short.Sums) :
  Result (program.Plan × (alloc.vec.Vec draw.short.Sums))
  := do
  loop
    (fun (iter1, sums1) => draw.short.draw_loop1_loop1.body plan all iter1
      sums1)
    (iter, sums)

/-- [seed_engine::draw::short::draw]: loop body 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.draw_loop1.body
  («from» : Std.Usize) («to» : Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (streams : Slice (Array Std.U8 64#usize))
  (all : alloc.vec.Vec Std.Usize) (weights : draw.short.Weights)
  (primes : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (t1 : keys.Terms) (plan : program.Plan) (reader : long.Reader)
  (sums : alloc.vec.Vec draw.short.Sums)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (held : draw.short.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keys.Terms ×
    program.Plan × long.Reader × (alloc.vec.Vec draw.short.Sums) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × draw.short.Held)
    (program.Plan × long.Reader × (alloc.vec.Vec draw.short.Sums)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (plan, reader, sums))
  | some «at» =>
    let set ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
        «at»
    let key ← Slice.index_usize streams «at»
    let residue ← draw.short.Weights.residue weights set
    let i1 ← «to» - «from»
    let (reader1, held1) ←
      long.Reader.pour draw.short.Held.Insts.Seed_engineExtSink reader key
        «from» i1 held
    let i2 := alloc.vec.Vec.len all
    let (t2, plan1, sums1, y1, held2) ←
      draw.short.draw_loop1_loop0 «from» { start := 0#usize, «end» := i2 } t1 i
        a v v1 v2 v3 v4 t o a1 o1 plan all weights primes sums y held1 «at» set
        key residue
    let i3 ← «at» + 1#usize
    let i4 ← draw.short.SPAN
    let b ← core.num.Usize.is_multiple_of i3 i4
    let i5 ← if b
             then ok (alloc.vec.Vec.len all)
             else ok 0#usize
    let (plan2, sums2) ←
      draw.short.draw_loop1_loop1 { start := 0#usize, «end» := i5 } plan1 all
        sums1
    ok (cont (iter1, t2, plan2, reader1, sums2, y1, held2))

/-- [seed_engine::draw::short::draw]: loop 1:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.draw_loop1
  («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (plan : program.Plan)
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (all : alloc.vec.Vec Std.Usize) (weights : draw.short.Weights)
  (primes : alloc.vec.Vec Std.U64) (sums : alloc.vec.Vec draw.short.Sums)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (held : draw.short.Held) :
  Result (program.Plan × long.Reader × (alloc.vec.Vec draw.short.Sums))
  := do
  loop
    (fun (iter1, t2, plan1, reader1, sums1, y1, held1) =>
      draw.short.draw_loop1.body «from» «to» i a v v1 v2 v3 v4 t1 o a1 o1
      streams all weights primes iter1 t2 plan1 reader1 sums1 y1 held1)
    (iter, t, plan, reader, sums, y, held)

/-- [seed_engine::draw::short::draw]: loop body 4:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.short.draw_loop2.body
  (plan : program.Plan) (drawn : Slice (alloc.vec.Vec Std.Usize))
  (all : alloc.vec.Vec Std.Usize) (sums : alloc.vec.Vec draw.short.Sums)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) plan.regions i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let v ← Slice.index_usize drawn i2
    let s := alloc.vec.Vec.deref v
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        draw.short.Sums) sums i
    let store2 ← draw.short.finish plan r s s1 store1
    ok (cont (iter1, store2))

/-- [seed_engine::draw::short::draw]: loop 4:
    Source: 'seed-engine/src/draw/short.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.short.draw_loop2
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (drawn : Slice (alloc.vec.Vec Std.Usize)) (store1 : store.Store)
  (all : alloc.vec.Vec Std.Usize) (sums : alloc.vec.Vec draw.short.Sums) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2) => draw.short.draw_loop2.body plan drawn all sums
      iter1 store2)
    (iter, store1)

/-- [seed_engine::draw::short::draw]:
    Source: 'seed-engine/src/draw/short.rs' -/
def _root_.seed_engine.draw.short.draw
  (keys1 : keys.Keys) (plan : program.Plan)
  (span : ((alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize))
  (drawn : Slice (alloc.vec.Vec Std.Usize))
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (store1 : store.Store) :
  Result (long.Reader × store.Store)
  := do
  let (all, «from», «to») := span
  let weights ← draw.short.Weights.new keys1
  let s := alloc.vec.Vec.deref all
  let primes ← draw.short.primes keys1 plan s
  let i := alloc.vec.Vec.len all
  let (plan1, sums) ←
    draw.short.draw_loop0 { start := 0#usize, «end» := i } keys1 plan all
      (alloc.vec.Vec.new draw.short.Sums)
  let i1 ← 4#usize * draw.short.BLOCKS
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← «to» - «from»
  let i3 ← 2#usize * i2
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let i4 := alloc.vec.Vec.len keys1.sets
  let (plan2, reader1, sums1) ←
    draw.short.draw_loop1 «from» «to» { start := 0#usize, «end» := i4 }
      keys1.terms keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds
      keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal
      plan1 streams reader all weights primes sums y z
  let i5 := alloc.vec.Vec.len all
  let store2 ←
    draw.short.draw_loop2 { start := 0#usize, «end» := i5 } plan2 drawn store1
      all sums1
  ok (reader1, store2)

/-- [seed_engine::draw::tens::RUN]
    Source: 'seed-engine/src/draw/tens.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.tens.RUN : Std.Usize := 32#usize

/-- [seed_engine::draw::tens::MOST_SPAN]
    Source: 'seed-engine/src/draw/tens.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.tens.MOST_SPAN : Std.Usize := 64#usize

/-- [seed_engine::draw::tens::SPAN]
    Source: 'seed-engine/src/draw/tens.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.tens.SPAN : Std.Usize := draw.tens.MOST_SPAN

/-- [seed_engine::draw::tens::{impl core::ops::drop::Drop for seed_engine::draw::tens::Sums}::drop]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.Insts.CoreOpsDropDrop.drop
  (self : draw.tens.Sums) : Result draw.tens.Sums := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.both
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.third
  ok { self with both := v, third := v1 }

/-- [seed_engine::draw::tens::group]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.group
  (bytes : Slice Std.U8) (i : Std.Usize) : Result Std.U32 := do
  let b := Array.repeat 4#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let i1 ← 4#usize * i
  let i2 ← 4#usize * i
  let i3 ← i2 + 4#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := i1, «end» := i3 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let b1 := to_slice_mut_back s2
  ok (core.num.U32.from_le_bytes b1)

/-- [seed_engine::draw::tens::refused]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.refused_loop.body
  (bytes : Slice Std.U8) (k1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (marks : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some i =>
    let i1 ← draw.tens.group bytes i
    let i2 ← 10#usize * k1
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1023#u32)
    let i5 ← lift (core.num.U32.wrapping_add i4 3#u32)
    let «over» ← i5 <<< 21#i32
    let i6 ← lift (UScalar.hcast .I32 «over»)
    let i7 ← i6 >>> 31#i32
    let i8 ← lift (IScalar.hcast .U32 i7)
    let i9 ← 1#u32 <<< i
    let i10 ← lift (i8 &&& i9)
    let marks1 ← lift (marks ||| i10)
    ok (cont (iter1, marks1))

/-- [seed_engine::draw::tens::refused]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.refused_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (k1 : Std.Usize) (marks : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, marks1) => draw.tens.refused_loop.body bytes k1 iter1 marks1)
    (iter, marks)

/-- [seed_engine::draw::tens::refused]:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[reducible]
def _root_.seed_engine.draw.tens.refused
  (bytes : Slice Std.U8) (k1 : Std.Usize) : Result Std.U32 := do
  draw.tens.refused_loop { start := 0#usize, «end» := draw.tens.RUN } bytes k1
    0#u32

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::run]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.Sums.run_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × (Slice
    Std.U32) × (Slice Std.U32)) (Std.U32 × (Slice Std.U32) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», a, b))
  | some i =>
    let x ← draw.tens.group bytes i
    let i1 ← lift (x &&& 1023#u32)
    let i2 ← x <<< 6#i32
    let i3 ← 1023#u32 <<< 16#i32
    let i4 ← lift (i2 &&& i3)
    let both ← lift (i1 ||| i4)
    let i5 ← x >>> 20#i32
    let third ← lift (i5 &&& 1023#u32)
    let i6 ← lift (core.num.U32.wrapping_add both 196611#u32)
    let i7 ← lift (core.num.U32.wrapping_add third 3#u32)
    let i8 ← lift (i6 ||| i7)
    let over1 ← lift («over» ||| i8)
    let i9 ← Slice.index_usize a i
    let i10 ← lift (core.num.U32.wrapping_add i9 both)
    let s ← Slice.update a i i10
    let i11 ← Slice.index_usize b i
    let i12 ← lift (core.num.U32.wrapping_add i11 third)
    let s1 ← Slice.update b i i12
    ok (cont (iter1, over1, s, s1))

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::run]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.Sums.run_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («over» : Std.U32) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Std.U32 × (Slice Std.U32) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, over1, a1, b1) => draw.tens.Sums.run_loop.body bytes iter1
      over1 a1 b1)
    (iter, «over», a, b)

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::run]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.run
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result (Std.U32 × draw.tens.Sums)
  := do
  let i := Slice.len bytes
  let n ← i / 4#usize
  let i1 ← «at» + n
  let (a, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) self.both { start := «at», «end» := i1 }
  let i2 ← «at» + n
  let (b, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) self.third { start := «at», «end» := i2 }
  let («over», a1, b1) ←
    draw.tens.Sums.run_loop { start := 0#usize, «end» := n } bytes 0#u32 a b
  let i3 ← «over» >>> 10#i32
  let i4 ← «over» >>> 26#i32
  let i5 ← lift (i3 ||| i4)
  let i6 ← lift (i5 &&& 1#u32)
  let v := index_mut_back a1
  let v1 := index_mut_back1 b1
  ok (i6, { self with both := v, third := v1 })

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::add]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.add
  (self : draw.tens.Sums) («at» : Std.Usize) (x : Std.U32) :
  Result draw.tens.Sums
  := do
  let i ← «at» % 3#usize
  let i1 ← i / 2#usize
  let i2 ← lift (UScalar.cast .U32 i1)
  let third ← core.num.U32.wrapping_neg i2
  let i3 ← «at» / 3#usize
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.both i3
  let i5 ← «at» % 3#usize
  let i6 ← i5 % 2#usize
  let i7 ← 16#usize * i6
  let i8 ← x <<< i7
  let i9 ← lift (~~~ third)
  let i10 ← lift (i8 &&& i9)
  let i11 ← lift (core.num.U32.wrapping_add i4 i10)
  let i12 ← «at» / 3#usize
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.both i12
  let i13 ← «at» / 3#usize
  let i14 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.third i13
  let i15 ← lift (x &&& third)
  let i16 ← lift (core.num.U32.wrapping_add i14 i15)
  let i17 ← «at» / 3#usize
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.third i17
  let v := index_mut_back i11
  let v1 := index_mut_back1 i16
  ok { self with both := v, third := v1 }

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::mend]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.Sums.mend_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (marks : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some k1 =>
    let i ← draw.tens.refused bytes k1
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← draw.tens.RUN * k1
    let i3 ← i1 <<< i2
    let marks1 ← lift (marks ||| i3)
    ok (cont (iter1, marks1))

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::mend]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.Sums.mend_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (marks : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, marks1) => draw.tens.Sums.mend_loop0.body bytes iter1 marks1)
    (iter, marks)

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::mend]: loop body 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.Sums.mend_loop1.body
  («at» : Std.Usize) (bytes : Slice Std.U8) (self : draw.tens.Sums)
  (marks : Std.U128) :
  Result (ControlFlow (draw.tens.Sums × Std.U128) draw.tens.Sums)
  := do
  if marks != 0#u128
  then
    let i ← core.num.U128.trailing_zeros marks
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 % draw.tens.RUN
    let i3 ← core.num.U128.trailing_zeros marks
    let i4 ← lift (UScalar.cast .Usize i3)
    let k1 ← i4 / draw.tens.RUN
    let i5 ← «at» + i2
    let i6 ← 3#usize * i5
    let i7 ← i6 + k1
    let i8 ← draw.tens.group bytes i2
    let i9 ← 10#usize * k1
    let i10 ← i8 >>> i9
    let i11 ← lift (i10 &&& 1023#u32)
    let i12 ← core.num.U32.wrapping_neg i11
    let self1 ← draw.tens.Sums.add self i7 i12
    let i13 ← «at» + i2
    let i14 ← 3#usize * i13
    let i15 ← i14 + k1
    let v ← alloc.vec.Vec.push self1.refused i15
    let i16 ← marks - 1#u128
    let marks1 ← lift (marks &&& i16)
    ok (cont ({ self1 with refused := v }, marks1))
  else ok (done self)

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::mend]: loop 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.Sums.mend_loop1
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8)
  (marks : Std.U128) :
  Result draw.tens.Sums
  := do
  loop
    (fun (self1, marks1) => draw.tens.Sums.mend_loop1.body «at» bytes self1
      marks1)
    (self, marks)

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::mend]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.mend
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result draw.tens.Sums
  := do
  let i ← 4#usize * draw.tens.RUN
  let bytes1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := i }
  let marks ←
    draw.tens.Sums.mend_loop0 { start := 0#usize, «end» := 3#usize } bytes1
      0#u128
  let marks1 ← ct.open core.marker.CopyU128 marks
  draw.tens.Sums.mend_loop1 self «at» bytes1 marks1

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::tail]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.tail
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result draw.tens.Sums
  := do
  let (i, self1) ← draw.tens.Sums.run self «at» bytes
  let i1 ← ct.open core.marker.CopyU32 i
  if i1 = 1#u32
  then
    let filled := Array.repeat 128#usize 0#u8
    let i2 := Slice.len bytes
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) filled
        { «end» := i2 }
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes
    let filled1 := index_mut_back s1
    let s2 ← lift (Array.to_slice filled1)
    draw.tens.Sums.mend self1 «at» s2
  else ok self1

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::runs]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.Sums.runs_loop0.body
  («at» : Std.Usize) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : draw.tens.Sums)
  (marks : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.tens.Sums ×
    Std.U32) (draw.tens.Sums × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, marks))
  | some r =>
    let i ← draw.tens.RUN * r
    let i1 ← «at» + i
    let i2 ← 4#usize * draw.tens.RUN
    let i3 ← i2 * r
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := i3 }
    let i4 ← 4#usize * draw.tens.RUN
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := i4 }
    let (i5, self1) ← draw.tens.Sums.run self i1 s1
    let i6 ← i5 <<< r
    let marks1 ← lift (marks ||| i6)
    ok (cont (iter1, self1, marks1))

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::runs]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.Sums.runs_loop0
  (iter : core.ops.range.Range Std.Usize) (self : draw.tens.Sums)
  («at» : Std.Usize) (bytes : Slice Std.U8) (marks : Std.U32) :
  Result (draw.tens.Sums × Std.U32)
  := do
  loop
    (fun (iter1, self1, marks1) => draw.tens.Sums.runs_loop0.body «at» bytes
      iter1 self1 marks1)
    (iter, self, marks)

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::runs]: loop body 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.Sums.runs_loop1.body
  («at» : Std.Usize) (bytes : Slice Std.U8) (self : draw.tens.Sums)
  (marks : Std.U32) :
  Result (ControlFlow (draw.tens.Sums × Std.U32) draw.tens.Sums)
  := do
  if marks != 0#u32
  then
    let i ← core.num.U32.trailing_zeros marks
    let r ← lift (UScalar.cast .Usize i)
    let i1 ← draw.tens.RUN * r
    let i2 ← «at» + i1
    let i3 ← 4#usize * draw.tens.RUN
    let i4 ← i3 * r
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := i4 }
    let self1 ← draw.tens.Sums.mend self i2 s
    let i5 ← marks - 1#u32
    let marks1 ← lift (marks &&& i5)
    ok (cont (self1, marks1))
  else ok (done self)

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::runs]: loop 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.Sums.runs_loop1
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8)
  (marks : Std.U32) :
  Result draw.tens.Sums
  := do
  loop
    (fun (self1, marks1) => draw.tens.Sums.runs_loop1.body «at» bytes self1
      marks1)
    (self, marks)

/-- [seed_engine::draw::tens::{seed_engine::draw::tens::Sums}::runs]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.runs
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result draw.tens.Sums
  := do
  let i := Slice.len bytes
  let i1 ← 4#usize * draw.tens.RUN
  let whole ← i / i1
  let (self1, marks) ←
    draw.tens.Sums.runs_loop0 { start := 0#usize, «end» := whole } self «at»
      bytes 0#u32
  let i2 ← draw.tens.RUN * whole
  let i3 ← «at» + i2
  let i4 ← 4#usize * draw.tens.RUN
  let i5 ← i4 * whole
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := i5 }
  let self2 ← draw.tens.Sums.tail self1 i3 s
  let marks1 ← ct.open core.marker.CopyU32 marks
  draw.tens.Sums.runs_loop1 self2 «at» bytes marks1

/-- [seed_engine::draw::tens::{impl seed_engine::ext::Sink for seed_engine::draw::tens::Sums}::take]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineExtSink.take_loop.body
  («at» : Std.Usize) (bytes : Slice Std.U8) (self : draw.tens.Sums)
  («from» : Std.Usize) :
  Result (ControlFlow (draw.tens.Sums × Std.Usize) draw.tens.Sums)
  := do
  let i := Slice.len bytes
  if «from» < i
  then
    let i1 := Slice.len bytes
    let i2 ← i1 - «from»
    let i3 ← 128#usize * draw.tens.RUN
    let len ←
      if i2 < i3
      then let i4 := Slice.len bytes
           i4 - «from»
      else 128#usize * draw.tens.RUN
    let i4 ← 4#usize * «at»
    let i5 ← «from» / 4#usize
    let i6 ← i4 + i5
    let i7 ← «from» + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := «from», «end» := i7 }
    let self1 ← draw.tens.Sums.runs self i6 s
    let from1 ← «from» + len
    ok (cont (self1, from1))
  else ok (done self)

/-- [seed_engine::draw::tens::{impl seed_engine::ext::Sink for seed_engine::draw::tens::Sums}::take]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineExtSink.take_loop
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) :
  Result draw.tens.Sums
  := do
  loop
    (fun (self1, from1) =>
      draw.tens.Sums.Insts.Seed_engineExtSink.take_loop.body «at» bytes self1
      from1)
    (self, «from»)

/-- [seed_engine::draw::tens::{impl seed_engine::ext::Sink for seed_engine::draw::tens::Sums}::take]:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[reducible]
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineExtSink.take
  (self : draw.tens.Sums) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result draw.tens.Sums
  := do
  draw.tens.Sums.Insts.Seed_engineExtSink.take_loop self «at» bytes 0#usize

/-- Trait implementation: [seed_engine::draw::tens::{impl seed_engine::ext::Sink for seed_engine::draw::tens::Sums}]
    Source: 'seed-engine/src/draw/tens.rs' -/
@[reducible]
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineExtSink : ext.Sink draw.tens.Sums := {
  take := draw.tens.Sums.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::draw::tens::{impl seed_engine::long::Strings for seed_engine::draw::tens::Sums}::replace]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineLongStrings.replace
  (self : draw.tens.Sums) (i : Std.Usize) (x : Std.U32) :
  Result draw.tens.Sums
  := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.refused i
  draw.tens.Sums.add self i1 x

/-- [seed_engine::draw::tens::{impl seed_engine::long::Strings for seed_engine::draw::tens::Sums}::refused]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineLongStrings.refused
  (self : draw.tens.Sums) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.refused)

/-- [seed_engine::draw::tens::{impl seed_engine::long::Strings for seed_engine::draw::tens::Sums}::SHORT]
    Source: 'seed-engine/src/draw/tens.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineLongStrings.SHORT : Bool := true

/-- Trait implementation: [seed_engine::draw::tens::{impl seed_engine::long::Strings for seed_engine::draw::tens::Sums}]
    Source: 'seed-engine/src/draw/tens.rs' -/
@[reducible]
def _root_.seed_engine.draw.tens.Sums.Insts.Seed_engineLongStrings : long.Strings draw.tens.Sums
  := {
  SHORT := ok draw.tens.Sums.Insts.Seed_engineLongStrings.SHORT
  extSinkInst := draw.tens.Sums.Insts.Seed_engineExtSink
  refused := draw.tens.Sums.Insts.Seed_engineLongStrings.refused
  replace := draw.tens.Sums.Insts.Seed_engineLongStrings.replace
}

/-- [seed_engine::draw::{impl core::clone::Clone for seed_engine::draw::Held}::clone]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Held.Insts.CoreCloneClone.clone
  (self : draw.Held) : Result draw.Held := do
  ok self

/-- Trait implementation: [seed_engine::draw::{impl core::clone::Clone for seed_engine::draw::Held}]
    Source: 'seed-engine/src/draw.rs' -/
@[reducible]
def _root_.seed_engine.draw.Held.Insts.CoreCloneClone : core.clone.Clone draw.Held := {
  clone := draw.Held.Insts.CoreCloneClone.clone
}

/-- [seed_engine::draw::tens::sorted]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.sorted_loop0.body
  (held : Slice draw.Held) (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some i =>
    let h ← Slice.index_usize held i
    let i1 ← lift (UScalar.cast .Usize h.short)
    let i2 ← i1 + 1#usize
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        next i2
    let i4 ← i3 + 1#usize
    let next1 := index_mut_back i4
    ok (cont (iter1, next1))

/-- [seed_engine::draw::tens::sorted]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.sorted_loop0
  (iter : core.ops.range.Range Std.Usize) (held : Slice draw.Held)
  (next : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, next1) => draw.tens.sorted_loop0.body held iter1 next1)
    (iter, next)

/-- [seed_engine::draw::tens::sorted]: loop body 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.sorted_loop1.body
  (iter : core.ops.range.Range Std.Usize) (next : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        next x
    let i1 ← x + 1#usize
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        next i1
    let i3 ← i2 + i
    let next1 := index_mut_back i3
    ok (cont (iter1, next1))

/-- [seed_engine::draw::tens::sorted]: loop 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.sorted_loop1
  (iter : core.ops.range.Range Std.Usize) (next : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, next1) => draw.tens.sorted_loop1.body iter1 next1)
    (iter, next)

/-- [seed_engine::draw::tens::sorted]: loop body 2:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.sorted_loop2.body
  (held : Slice draw.Held) (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec draw.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec draw.Held)) (alloc.vec.Vec draw.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ← Slice.index_usize held i
    let h1 ← Slice.index_usize held i
    let i1 ← lift (UScalar.cast .Usize h1.short)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        next i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice draw.Held)
        out i2
    let h2 ← Slice.index_usize held i
    let i3 ← lift (UScalar.cast .Usize h2.short)
    let (i4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        next i3
    let i5 ← i4 + 1#usize
    let next1 := index_mut_back1 i5
    let out1 := index_mut_back h
    ok (cont (iter1, next1, out1))

/-- [seed_engine::draw::tens::sorted]: loop 2:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.sorted_loop2
  (iter : core.ops.range.Range Std.Usize) (held : Slice draw.Held)
  (next : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec draw.Held) :
  Result (alloc.vec.Vec draw.Held)
  := do
  loop
    (fun (iter1, next1, out1) => draw.tens.sorted_loop2.body held iter1 next1
      out1)
    (iter, next, out)

/-- [seed_engine::draw::tens::sorted]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.sorted
  (held : Slice draw.Held) : Result (alloc.vec.Vec draw.Held) := do
  let i ← lift (UScalar.cast .Usize fp.MOD)
  let i1 ← i + 1#usize
  let next ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
  let out ← alloc.slice.Slice.to_vec draw.Held.Insts.CoreCloneClone held
  let i2 := Slice.len held
  let next1 ←
    draw.tens.sorted_loop0 { start := 0#usize, «end» := i2 } held next
  let i3 ← lift (UScalar.cast .Usize fp.MOD)
  let next2 ← draw.tens.sorted_loop1 { start := 0#usize, «end» := i3 } next1
  let i4 := Slice.len held
  draw.tens.sorted_loop2 { start := 0#usize, «end» := i4 } held next2 out

/-- [seed_engine::draw::tens::add_half]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.add_half_loop.body
  («from» : Slice Std.U32) (shift : Std.Usize) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← Slice.index_usize «from» i
    let i3 ← i2 >>> shift
    let i4 ← lift (i3 &&& 65535#u32)
    let i5 ← lift (core.num.U32.wrapping_mul i4 weight)
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← lift (core.num.U64.wrapping_add i1 i6)
    let s ← Slice.update «to» i i7
    ok (cont (iter1, s))

/-- [seed_engine::draw::tens::add_half]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.add_half_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  («from» : Slice Std.U32) (shift : Std.Usize) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => draw.tens.add_half_loop.body «from» shift weight iter1
      to1)
    (iter, «to»)

/-- [seed_engine::draw::tens::add_half]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.add_half
  («to» : Slice Std.U64) («from» : Slice Std.U32) (shift : Std.Usize)
  (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  draw.tens.add_half_loop { start := 0#usize, «end» := i } «to» «from» shift
    weight

/-- [seed_engine::draw::tens::add]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.add_loop.body
  (first : Std.Usize) (count : Std.Usize) (weight : Std.U32) (room : Std.Usize)
  (both : Slice Std.U32) (third : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (wide : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some k1 =>
    let i ← first + k1
    let i1 ← i * room
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) wide
        { start := i1 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := count }
    if k1 < 2#usize
    then
      let i2 ← k1 % 2#usize
      let i3 ← 16#usize * i2
      let s2 ← draw.tens.add_half s1 both i3 weight
      let s3 := index_mut_back1 s2
      let wide1 := index_mut_back s3
      ok (cont (iter1, wide1))
    else
      let i2 ← k1 % 2#usize
      let i3 ← 16#usize * i2
      let s2 ← draw.tens.add_half s1 third i3 weight
      let s3 := index_mut_back1 s2
      let wide1 := index_mut_back s3
      ok (cont (iter1, wide1))

/-- [seed_engine::draw::tens::add]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.add_loop
  (iter : core.ops.range.Range Std.Usize) (wide : Slice Std.U64)
  (first : Std.Usize) (count : Std.Usize) (weight : Std.U32) (room : Std.Usize)
  (both : Slice Std.U32) (third : Slice Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, wide1) => draw.tens.add_loop.body first count weight room both
      third iter1 wide1)
    (iter, wide)

/-- [seed_engine::draw::tens::add]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.add
  (wide : Slice Std.U64) (first : Std.Usize) (sums : draw.tens.Sums)
  (count : Std.Usize) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let room := alloc.vec.Vec.len sums.both
  let both ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      sums.both { «end» := count }
  let third ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      sums.third { «end» := count }
  draw.tens.add_loop { start := 0#usize, «end» := 3#usize } wide first count
    weight room both third

/-- [seed_engine::draw::tens::flush]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.flush
  (wide : Slice Std.U64) (sums : draw.tens.Sums) (count : Std.Usize)
  (weight : Std.U32) (own : Bool) :
  Result ((Slice Std.U64) × draw.tens.Sums)
  := do
  let wide1 ← draw.tens.add wide 0#usize sums count weight
  let wide2 ←
    if own
    then draw.tens.add wide1 3#usize sums count 1#u32
    else ok wide1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums.both)
  let s1 ← core.slice.Slice.fill core.clone.CloneU32 s 0#u32
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums.third)
  let s3 ← core.slice.Slice.fill core.clone.CloneU32 s2 0#u32
  let v := deref_mut_back s1
  let v1 := deref_mut_back1 s3
  ok (wide2, { sums with both := v, third := v1 })

/-- [seed_engine::draw::tens::ends]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.ends
  (held : Slice draw.Held) (i : Std.Usize) (count : Std.Usize) :
  Result Bool
  := do
  if count = draw.tens.SPAN
  then ok true
  else
    let i1 ← i + 1#usize
    let i2 := Slice.len held
    if i1 = i2
    then ok true
    else
      let i3 ← i + 1#usize
      let h ← Slice.index_usize held i3
      let h1 ← Slice.index_usize held i
      ok (h.short != h1.short)

/-- [seed_engine::draw::tens::pour]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.pour_loop.body
  (streams : Slice (Array Std.U8 64#usize)) (held : Slice draw.Held)
  (first : Std.Usize) (count : Std.Usize) (own : Bool)
  (iter : core.ops.range.Range Std.Usize) (reader : long.Reader)
  (sums : draw.tens.Sums) (wide : Slice Std.U64) (sets : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × long.Reader ×
    draw.tens.Sums × (Slice Std.U64) × Std.Usize) (long.Reader × draw.tens.Sums
    × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reader, sums, wide))
  | some i =>
    let v ← alloc.vec.Vec.clear Global sums.refused
    let h ← Slice.index_usize held i
    let a ← Slice.index_usize streams h.at
    let (reader1, sums1) ←
      long.Reader.pour_strings draw.tens.Sums.Insts.Seed_engineLongStrings
        reader a first count { sums with refused := v }
    let sets1 ← sets + 1#usize
    let b ← draw.tens.ends held i sets1
    if b
    then
      let i1 ← 4#usize * count
      let h1 ← Slice.index_usize held i
      let (wide1, sums2) ← draw.tens.flush wide sums1 i1 h1.short own
      ok (cont (iter1, reader1, sums2, wide1, 0#usize))
    else ok (cont (iter1, reader1, sums1, wide, sets1))

/-- [seed_engine::draw::tens::pour]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.pour_loop
  (iter : core.ops.range.Range Std.Usize) (reader : long.Reader)
  (streams : Slice (Array Std.U8 64#usize)) (held : Slice draw.Held)
  (first : Std.Usize) (count : Std.Usize) (own : Bool) (sums : draw.tens.Sums)
  (wide : Slice Std.U64) (sets : Std.Usize) :
  Result (long.Reader × draw.tens.Sums × (Slice Std.U64))
  := do
  loop
    (fun (iter1, reader1, sums1, wide1, sets1) => draw.tens.pour_loop.body
      streams held first count own iter1 reader1 sums1 wide1 sets1)
    (iter, reader, sums, wide, sets)

/-- [seed_engine::draw::tens::pour]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.pour
  (reader : long.Reader) (streams : Slice (Array Std.U8 64#usize))
  (held : Slice draw.Held) (t : (Std.Usize × Std.Usize × Bool))
  (sums : draw.tens.Sums) (wide : Slice Std.U64) :
  Result (long.Reader × draw.tens.Sums × (Slice Std.U64))
  := do
  let (first, count, own) := t
  let i := Slice.len held
  draw.tens.pour_loop { start := 0#usize, «end» := i } reader streams held
    first count own sums wide 0#usize

/-- [seed_engine::draw::tens::thirds]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.thirds_loop.body
  (first : Std.Usize) (wide : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some i =>
    let i1 ← Slice.index_usize wide i
    let i2 ← fp.reduce_word i1
    let i3 ← 3#usize * i
    let i4 ← first + i3
    let s ← Slice.update run1 i4 i2
    ok (cont (iter1, s))

/-- [seed_engine::draw::tens::thirds]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.thirds_loop
  (iter : core.ops.range.Range Std.Usize) (run1 : Slice Std.U32)
  (first : Std.Usize) (wide : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, run2) => draw.tens.thirds_loop.body first wide iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::tens::thirds]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.thirds
  (run1 : Slice Std.U32) (first : Std.Usize) (wide : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len wide
  draw.tens.thirds_loop { start := 0#usize, «end» := i } run1 first wide

/-- [seed_engine::draw::tens::strings]: loop body 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.strings_loop0_loop0.body
  (room : Std.Usize) (wide : alloc.vec.Vec Std.U64) («from» : Std.Usize)
  («to» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (run1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some k1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut run1)
    let i ← k1 / 3#usize
    let i1 ← i * room
    let i2 ← 3#usize * i1
    let i3 ← k1 % 3#usize
    let i4 ← i2 + i3
    let i5 ← k1 * room
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) wide { start := i5 }
    let i6 ← «to» - «from»
    let i7 ← 4#usize * i6
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := i7 }
    let s3 ← draw.tens.thirds s i4 s2
    let run2 := deref_mut_back s3
    ok (cont (iter1, run2))

/-- [seed_engine::draw::tens::strings]: loop 1:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.strings_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (room : Std.Usize)
  (wide : alloc.vec.Vec Std.U64) (run1 : alloc.vec.Vec Std.U32)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, run2) => draw.tens.strings_loop0_loop0.body room wide «from»
      «to» iter1 run2)
    (iter, run1)

/-- [seed_engine::draw::tens::strings]: loop body 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.tens.strings_loop0.body
  (streams : Slice (Array Std.U8 64#usize)) (u : program.Use)
  (f : program.Family) (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (i2 : Std.Usize) (i3 : Std.Usize) (own : Bool) (blocks : Std.Usize)
  (chunk : Std.Usize) (held : alloc.vec.Vec draw.Held) (room : Std.Usize)
  (planes : Std.Usize) (reader : long.Reader)
  (parts : Slice (draw.Part Std.U32)) (sums : draw.tens.Sums)
  (wide : alloc.vec.Vec Std.U64) (run1 : alloc.vec.Vec Std.U32)
  («from» : Std.Usize) (next : Std.Usize) :
  Result (ControlFlow (long.Reader × (Slice (draw.Part Std.U32)) ×
    draw.tens.Sums × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U32) ×
    Std.Usize × Std.Usize) (long.Reader × (Slice (draw.Part Std.U32)) ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U32)))
  := do
  if «from» < blocks
  then
    let «to» ←
      draw.run_end chunk
        {
          stream := u,
          family := f,
          unit := u1,
          slot := i,
          also := i1,
          «name» := p,
          copy := o,
          apart := b,
          len := i2,
          start := i3
        } «from» blocks
    let s := alloc.vec.Vec.deref held
    let i4 ← i3 + «from»
    let i5 ← «to» - «from»
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut wide)
    let (reader1, sums1, s2) ←
      draw.tens.pour reader streams s (i4, i5, own) sums s1
    let wide1 := deref_mut_back s2
    let run2 ←
      draw.tens.strings_loop0_loop0 { start := 0#usize, «end» := planes } room
        wide1 run1 «from» «to»
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut wide1)
    let s4 ← core.slice.Slice.fill core.clone.CloneU64 s3 0#u64
    let s5 := alloc.vec.Vec.deref run2
    let i6 ← 3#usize * room
    let i7 ← 12#usize * «from»
    let i8 ← «to» - «from»
    let i9 ← 12#usize * i8
    let (next1, parts1) ←
      draw.spread core.marker.CopyU32 parts next s5 (1#usize, i6) i7 i9
    let wide2 := deref_mut_back1 s4
    ok (cont (reader1, parts1, sums1, wide2, run2, «to», next1))
  else ok (done (reader, parts, wide, run1))

/-- [seed_engine::draw::tens::strings]: loop 0:
    Source: 'seed-engine/src/draw/tens.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.tens.strings_loop0
  (reader : long.Reader) (streams : Slice (Array Std.U8 64#usize))
  (u : program.Use) (f : program.Family) (u1 : program.Unit) (i : Std.Usize)
  (i1 : Std.U32) (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize)
  (b : Bool) (i2 : Std.Usize) (i3 : Std.Usize) (own : Bool)
  (parts : Slice (draw.Part Std.U32)) (blocks : Std.Usize) (chunk : Std.Usize)
  (held : alloc.vec.Vec draw.Held) (room : Std.Usize) (sums : draw.tens.Sums)
  (planes : Std.Usize) (wide : alloc.vec.Vec Std.U64)
  (run1 : alloc.vec.Vec Std.U32) («from» : Std.Usize) (next : Std.Usize) :
  Result (long.Reader × (Slice (draw.Part Std.U32)) × (alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (reader1, parts1, sums1, wide1, run2, from1, next1) =>
      draw.tens.strings_loop0.body streams u f u1 i i1 p o b i2 i3 own blocks
      chunk held room planes reader1 parts1 sums1 wide1 run2 from1 next1)
    (reader, parts, sums, wide, run1, «from», next)

/-- [seed_engine::draw::tens::strings]:
    Source: 'seed-engine/src/draw/tens.rs' -/
def _root_.seed_engine.draw.tens.strings
  (reader : long.Reader) (streams : Slice (Array Std.U8 64#usize))
  (region : program.Region) (held : Slice draw.Held) (own : Bool)
  (parts : Slice (draw.Part Std.U32)) :
  Result (long.Reader × (Slice (draw.Part Std.U32)))
  := do
  let blocks ← core.num.Usize.div_ceil region.len 12#usize
  let chunk ← long.Reader.chunk reader true
  let held1 ← draw.tens.sorted held
  let blocks1 ← if blocks < chunk
                then ok blocks
                else ok chunk
  let room ← 4#usize * blocks1
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 room
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 room
  let i ← lift (UScalar.cast_fromBool .Usize own)
  let i1 ← 3#usize * i
  let planes ← 3#usize + i1
  let i2 ← planes * room
  let wide ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 ← planes * room
  let run1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
  let (reader1, parts1, wide1, run2) ←
    draw.tens.strings_loop0 reader streams region.stream region.family
      region.unit region.slot region.also region.name region.copy region.apart
      region.len region.start own parts blocks chunk held1 room
      { both := v, third := v1, refused := (alloc.vec.Vec.new Std.Usize) }
      planes wide run1 0#usize 0#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) wide1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) run2
  ok (reader1, parts1)

/-- [seed_engine::draw::order]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.order_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.U8) (u : Std.Usize) (ratio : Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (small1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small1)
  | some a =>
    let i2 ← lift (UScalar.cast .U8 a)
    let i3 ← small.Small.mul { m := i, low := i1 } i2 ratio
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) small1 u
    let a2 ← Array.update a1 a i3
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [seed_engine::draw::order]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.order_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (small1 : alloc.vec.Vec (Array Std.U8 256#usize)) (u : Std.Usize)
  (ratio : Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, small2) => draw.order_loop0_loop0.body i i1 u ratio iter1
      small2)
    (iter, small1)

/-- [seed_engine::draw::order]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.order_loop0.body
  (n : Std.Usize) (i : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i1 : Std.Usize) (i2 : Std.Usize) (slot : Std.Usize) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize)
  (small1 : alloc.vec.Vec (Array Std.U8 256#usize))
  (residue : alloc.vec.Vec Std.U32) (short : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize)) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
    ((alloc.vec.Vec (Array Std.U8 256#usize)) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (small1, residue, short))
  | some u =>
    let i3 ← 1#u32 <<< u
    let i4 ← fp.phi_at i3 i2 slot
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        short u
    let i5 ← 1#u32 <<< u
    let i6 ←
      keys.Terms.slot { n, f := i, holders := a, long := l, slots := i1 } slot
    let ratio ← small.Small.phi_at e i5 i2 i6
    let i7 ← 1#usize <<< e.m
    let short1 := index_mut_back i4
    let small2 ←
      draw.order_loop0_loop0 { start := 0#usize, «end» := i7 } e.m e.low small1
        u ratio
    let i8 ← 1#u32 <<< u
    let i9 ← fq.phi_at i8 i2 slot
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        residue u
    let residue1 := index_mut_back1 i9
    ok (cont (iter1, small2, residue1, short1))

/-- [seed_engine::draw::order]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.order_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i1 : Std.Usize) (i2 : Std.Usize)
  (slot : Std.Usize) (e : small.Small)
  (small1 : alloc.vec.Vec (Array Std.U8 256#usize))
  (residue : alloc.vec.Vec Std.U32) (short : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Array Std.U8 256#usize)) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, small2, residue1, short1) => draw.order_loop0.body n i a l i1
      i2 slot e iter1 small2 residue1 short1)
    (iter, small1, residue, short)

/-- [seed_engine::draw::order]: loop body 3:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.order_loop1_loop0.body
  (small1 : alloc.vec.Vec (Array Std.U8 256#usize))
  (residue : alloc.vec.Vec Std.U32) (short : alloc.vec.Vec Std.U32)
  (i : Std.U8) (i1 : Std.U32) (i2 : Std.U32) (left : Std.U32) :
  Result (ControlFlow (Std.U8 × Std.U32 × Std.U32 × Std.U32) (Std.U8 × Std.U32
    × Std.U32))
  := do
  if left != 0#u32
  then
    let i3 ← core.num.U32.trailing_zeros left
    let u ← lift (UScalar.cast .Usize i3)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        256#usize)) small1 u
    let i4 ← lift (UScalar.cast .Usize i)
    let i5 ← Array.index_usize a i4
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        residue u
    let i7 ← mldsa.ring.mul i1 i6
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) short
        u
    let i9 ← fp.mul i2 i8
    let i10 ← left - 1#u32
    let left1 ← lift (left &&& i10)
    ok (cont (i5, i7, i9, left1))
  else ok (done (i, i1, i2))

/-- [seed_engine::draw::order]: loop 3:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.order_loop1_loop0
  (small1 : alloc.vec.Vec (Array Std.U8 256#usize))
  (residue : alloc.vec.Vec Std.U32) (short : alloc.vec.Vec Std.U32)
  (i : Std.U8) (i1 : Std.U32) (i2 : Std.U32) (left : Std.U32) :
  Result (Std.U8 × Std.U32 × Std.U32)
  := do
  loop
    (fun (i3, i4, i5, left1) => draw.order_loop1_loop0.body small1 residue
      short i3 i4 i5 left1)
    (i, i1, i2, left)

/-- [seed_engine::draw::order]: loop body 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.order_loop1.body
  (v : alloc.vec.Vec Std.U32) (small1 : alloc.vec.Vec (Array Std.U8 256#usize))
  (residue : alloc.vec.Vec Std.U32) (short : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec draw.Held)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec draw.Held))) (alloc.vec.Vec (alloc.vec.Vec draw.Held)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done by_weight)
  | some «at» =>
    let left ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    let (i, i1, i2) ←
      draw.order_loop1_loop0 small1 residue short 1#u8 1#u32 1#u32 left
    let i3 ← lift (UScalar.cast .Usize i)
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec draw.Held)) by_weight i3
    let v2 ←
      alloc.vec.Vec.push v1
        ({ «at», set := left, small := i, residue := i1, short := i2 } :
        draw.Held)
    let by_weight1 := index_mut_back v2
    ok (cont (iter1, by_weight1))

/-- [seed_engine::draw::order]: loop 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.order_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (small1 : alloc.vec.Vec (Array Std.U8 256#usize))
  (residue : alloc.vec.Vec Std.U32)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec draw.Held))
  (short : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec draw.Held))
  := do
  loop
    (fun (iter1, by_weight1) => draw.order_loop1.body v small1 residue short
      iter1 by_weight1)
    (iter, by_weight)

/-- [seed_engine::draw::order]: loop body 4:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.order_loop2.body
  (by_weight : alloc.vec.Vec (alloc.vec.Vec draw.Held))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec draw.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Held)) (alloc.vec.Vec draw.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← r >>> 1#i32
    let i1 ← lift (r ^^^ i)
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        draw.Held)) by_weight i1
    let s := alloc.vec.Vec.deref v
    let out1 ←
      alloc.vec.Vec.extend_from_slice draw.Held.Insts.CoreCloneClone out s
    ok (cont (iter1, out1))

/-- [seed_engine::draw::order]: loop 4:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.order_loop2
  (iter : core.ops.range.Range Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec draw.Held))
  (out : alloc.vec.Vec draw.Held) :
  Result (alloc.vec.Vec draw.Held)
  := do
  loop
    (fun (iter1, out1) => draw.order_loop2.body by_weight iter1 out1)
    (iter, out)

/-- [seed_engine::draw::order]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.order
  (keys1 : keys.Keys) (slot : Std.Usize) :
  Result (alloc.vec.Vec draw.Held)
  := do
  let e ← keys.Terms.small keys1.terms
  let a := Array.repeat 256#usize 0#u8
  let small1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8) a
      keys1.terms.n
  let residue ← alloc.vec.from_elem core.clone.CloneU32 0#u32 keys1.terms.n
  let by_weight ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      draw.Held.Insts.CoreCloneClone) (alloc.vec.Vec.new draw.Held) 256#usize
  let short ← alloc.vec.from_elem core.clone.CloneU32 0#u32 keys1.terms.n
  let (small2, residue1, short1) ←
    draw.order_loop0 { start := 0#usize, «end» := keys1.terms.n } keys1.terms.n
      keys1.terms.f keys1.terms.holders keys1.terms.long keys1.terms.slots
      keys1.me slot e small1 residue short
  let i := alloc.vec.Vec.len keys1.sets
  let by_weight1 ←
    draw.order_loop1 { start := 0#usize, «end» := i } keys1.sets small2
      residue1 by_weight short1
  let i1 := alloc.vec.Vec.len keys1.sets
  let out := alloc.vec.Vec.with_capacity draw.Held i1
  draw.order_loop2 { start := 0#usize, «end» := 256#usize } by_weight1 out

/-- [seed_engine::draw::{impl core::ops::drop::Drop for seed_engine::draw::Room}::drop]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Room.Insts.CoreOpsDropDrop.drop
  (self : draw.Room) : Result draw.Room := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.words
  ok { self with words := v }

/-- [seed_engine::draw::{seed_engine::draw::Room}::new]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Room.new (len : Std.Usize) : Result draw.Room := do
  let i ← len + 8#usize
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let s := alloc.vec.Vec.deref words
  let i1 ← ext.to_line s
  let i2 ← i1 % 8#usize
  ok { words, first := i2 }

/-- [seed_engine::draw::{seed_engine::draw::Room}::part]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Room.part
  (self : draw.Room) («at» : Std.Usize) (len : Std.Usize) :
  Result ((Slice Std.U64) × (Slice Std.U64 → draw.Room))
  := do
  let i ← self.first + «at»
  let i1 ← self.first + «at»
  let i2 ← i1 + len
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) self.words { start := i, «end» := i2 }
  let back := fun s1 => let v := index_mut_back s1
                        { self with words := v }
  ok (s, back)

/-- [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sum}::take]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.Sum.Insts.Seed_engineExtSink.take_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some w =>
    let i ← lanes.word bytes w
    let i1 ← Slice.index_usize sum w
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update sum w i2
    ok (cont (iter1, s))

/-- [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sum}::take]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.Sum.Insts.Seed_engineExtSink.take_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (sum : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => draw.Sum.Insts.Seed_engineExtSink.take_loop.body
      bytes iter1 sum1)
    (iter, sum)

/-- [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sum}::take]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sum.Insts.Seed_engineExtSink.take
  (self : draw.Sum) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result draw.Sum
  := do
  let i ← 2#usize * «at»
  let i1 := Slice.len bytes
  let i2 ← i1 / 8#usize
  let (sum, part_back) ← draw.Room.part self i i2
  let i3 := Slice.len sum
  let sum1 ←
    draw.Sum.Insts.Seed_engineExtSink.take_loop
      { start := 0#usize, «end» := i3 } bytes sum
  let r := part_back sum1
  ok r

/-- Trait implementation: [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sum}]
    Source: 'seed-engine/src/draw.rs' -/
@[reducible]
def _root_.seed_engine.draw.Sum.Insts.Seed_engineExtSink : ext.Sink draw.Sum := {
  take := draw.Sum.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::draw::words]: loop body 3:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.words_loop0_loop0_loop0_loop0.body
  (sum : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (plane : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plane)
  | some w =>
    let i ← Slice.index_usize sum w
    let i1 ← Slice.index_usize plane w
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update plane w i2
    ok (cont (iter1, s))

/-- [seed_engine::draw::words]: loop 3:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.words_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U64)
  (sum : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, plane1) => draw.words_loop0_loop0_loop0_loop0.body sum iter1
      plane1)
    (iter, plane)

/-- [seed_engine::draw::words]: loop body 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.words_loop0_loop0_loop0.body
  (held : Slice draw.Held) (room : Std.Usize) (i : Std.Usize)
  («then» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (run1 : alloc.vec.Vec Std.U64) (sum : draw.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × draw.Sum) ((alloc.vec.Vec Std.U64) × draw.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run1, sum))
  | some c =>
    let h ← Slice.index_usize held i
    let i1 ← lift (UScalar.cast .Usize h.small)
    let i2 ← lift (i1 ^^^ «then»)
    let i3 ← i2 >>> c
    let i4 ← lift (i3 &&& 1#usize)
    if i4 = 1#usize
    then
      let i5 ← c * room
      let i6 ← c + 1#usize
      let i7 ← i6 * room
      let (plane, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) run1 { start := i5, «end» := i7 }
      let (sum1, part_back) ← draw.Room.part sum 0#usize room
      let plane1 ←
        draw.words_loop0_loop0_loop0_loop0 { start := 0#usize, «end» := room }
          plane sum1
      let r := part_back sum1
      let run2 := index_mut_back plane1
      ok (cont (iter1, run2, r))
    else ok (cont (iter1, run1, sum))

/-- [seed_engine::draw::words]: loop 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.words_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (held : Slice draw.Held)
  (room : Std.Usize) (run1 : alloc.vec.Vec Std.U64) (sum : draw.Sum)
  (i : Std.Usize) («then» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × draw.Sum)
  := do
  loop
    (fun (iter1, run2, sum1) => draw.words_loop0_loop0_loop0.body held room i
      «then» iter1 run2 sum1)
    (iter, run1, sum)

/-- [seed_engine::draw::words]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.words_loop0_loop0.body
  (m : Std.Usize) (streams : Slice (Array Std.U8 64#usize)) (i : Std.Usize)
  (held : Slice draw.Held) (room : Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (reader : long.Reader) (run1 : alloc.vec.Vec Std.U64) (sum : draw.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × long.Reader ×
    (alloc.vec.Vec Std.U64) × draw.Sum) (long.Reader × (alloc.vec.Vec Std.U64)
    × draw.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reader, run1, sum))
  | some i1 =>
    let h ← Slice.index_usize held i1
    let a ← Slice.index_usize streams h.at
    let i2 ← i + «from»
    let i3 ← «to» - «from»
    let (reader1, sum1) ←
      long.Reader.pour draw.Sum.Insts.Seed_engineExtSink reader a i2 i3 sum
    let i4 ← i1 + 1#usize
    let i5 := Slice.len held
    let «then» ←
      if i4 < i5
      then
        do
        let i6 ← i1 + 1#usize
        let h1 ← Slice.index_usize held i6
        ok (UScalar.cast .Usize h1.small)
      else 1#usize <<< m
    let i6 ← m + 1#usize
    let (run2, sum2) ←
      draw.words_loop0_loop0_loop0 { start := 0#usize, «end» := i6 } held room
        run1 sum1 i1 «then»
    ok (cont (iter1, reader1, run2, sum2))

/-- [seed_engine::draw::words]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.words_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (reader : long.Reader) (streams : Slice (Array Std.U8 64#usize))
  (i : Std.Usize) (held : Slice draw.Held) (room : Std.Usize)
  (run1 : alloc.vec.Vec Std.U64) (sum : draw.Sum) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (long.Reader × (alloc.vec.Vec Std.U64) × draw.Sum)
  := do
  loop
    (fun (iter1, reader1, run2, sum1) => draw.words_loop0_loop0.body m streams
      i held room «from» «to» iter1 reader1 run2 sum1)
    (iter, reader, run1, sum)

/-- [seed_engine::draw::words]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.words_loop0.body
  (m : Std.Usize) (streams : Slice (Array Std.U8 64#usize)) (u : program.Use)
  (f : program.Family) (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (len : Std.Usize) (i2 : Std.Usize) (held : Slice draw.Held)
  (blocks : Std.Usize) (chunk : Std.Usize) (room : Std.Usize)
  (reader : long.Reader) (parts : Slice (draw.Part Std.U64))
  (run1 : alloc.vec.Vec Std.U64) (sum : draw.Sum) («from» : Std.Usize)
  (next : Std.Usize) :
  Result (ControlFlow (long.Reader × (Slice (draw.Part Std.U64)) ×
    (alloc.vec.Vec Std.U64) × draw.Sum × Std.Usize × Std.Usize) (long.Reader ×
    (Slice (draw.Part Std.U64)) × (alloc.vec.Vec Std.U64)))
  := do
  if «from» < blocks
  then
    let «to» ←
      draw.run_end chunk
        {
          stream := u,
          family := f,
          unit := u1,
          slot := i,
          also := i1,
          «name» := p,
          copy := o,
          apart := b,
          len,
          start := i2
        } «from» blocks
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum.words)
    let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut run1)
    let s3 ← core.slice.Slice.fill core.clone.CloneU64 s2 0#u64
    let i3 := Slice.len held
    let run2 := deref_mut_back1 s3
    let v := deref_mut_back s1
    let (reader1, run3, sum1) ←
      draw.words_loop0_loop0 { start := 0#usize, «end» := i3 } m reader streams
        i2 held room run2 { sum with words := v } «from» «to»
    let s4 := alloc.vec.Vec.deref run3
    let i4 ← 2#usize * «from»
    let i5 ← «to» - «from»
    let i6 ← 2#usize * i5
    let (next1, parts1) ←
      draw.spread core.marker.CopyU64 parts next s4 (m, room) i4 i6
    ok (cont (reader1, parts1, run3, sum1, «to», next1))
  else ok (done (reader, parts, run1))

/-- [seed_engine::draw::words]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.words_loop0
  (m : Std.Usize) (reader : long.Reader)
  (streams : Slice (Array Std.U8 64#usize)) (u : program.Use)
  (f : program.Family) (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (len : Std.Usize) (i2 : Std.Usize) (held : Slice draw.Held)
  (parts : Slice (draw.Part Std.U64)) (blocks : Std.Usize) (chunk : Std.Usize)
  (room : Std.Usize) (run1 : alloc.vec.Vec Std.U64) (sum : draw.Sum)
  («from» : Std.Usize) (next : Std.Usize) :
  Result (long.Reader × (Slice (draw.Part Std.U64)) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (reader1, parts1, run2, sum1, from1, next1) => draw.words_loop0.body m
      streams u f u1 i i1 p o b len i2 held blocks chunk room reader1 parts1
      run2 sum1 from1 next1)
    (reader, parts, run1, sum, «from», next)

/-- [seed_engine::draw::words]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.words
  (m : Std.Usize) (reader : long.Reader)
  (streams : Slice (Array Std.U8 64#usize)) (region : program.Region)
  (held : Slice draw.Held) (parts : Slice (draw.Part Std.U64)) :
  Result (long.Reader × (Slice (draw.Part Std.U64)))
  := do
  let blocks ← core.num.Usize.div_ceil region.len 2#usize
  let chunk ← long.Reader.chunk reader false
  let i ← 2#usize * chunk
  let room ← if region.len < i
             then 2#usize * blocks
             else 2#usize * chunk
  let i1 ← m + 1#usize
  let i2 ← i1 * room
  let run1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let r ← draw.Room.new room
  let (reader1, parts1, run2) ←
    draw.words_loop0 m reader streams region.stream region.family region.unit
      region.slot region.also region.name region.copy region.apart region.len
      region.start held parts blocks chunk room run1 r 0#usize 0#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) run2
  ok (reader1, parts1)

/-- [seed_engine::draw::BOTH]
    Source: 'seed-engine/src/draw.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.BOTH : Std.U64 := 36028792732385279#u64

/-- [seed_engine::draw::GAP]
    Source: 'seed-engine/src/draw.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.GAP : Std.U64 := 35180077129727#u64

/-- [seed_engine::draw::OVER]
    Source: 'seed-engine/src/draw.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.OVER : Std.U64 := 36028797027352576#u64

/-- [seed_engine::draw::RUN]
    Source: 'seed-engine/src/draw.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.draw.RUN : Std.Usize := 128#usize

/-- [seed_engine::draw::SPAN]
    Source: 'seed-engine/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.SPAN : Result Std.Usize := 1#usize <<< 17#i32

/-- [seed_engine::draw::{seed_engine::draw::Pair}::new]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Pair.new (len : Std.Usize) : Result draw.Pair := do
  let r ← draw.Room.new len
  let r1 ← draw.Room.new len
  ok { low := r, high := r1 }

/-- [seed_engine::draw::{seed_engine::draw::Pair}::add]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Pair.add
  (self : draw.Pair) (string : Std.Usize) (x : Std.U64) :
  Result draw.Pair
  := do
  let b ← core.num.Usize.is_multiple_of string 2#usize
  if b
  then
    let i ← string / 2#usize
    let (sum, part_back) ← draw.Room.part self.low i 1#usize
    let i1 ← Slice.index_usize sum 0#usize
    let i2 ← lift (core.num.U64.wrapping_add i1 x)
    let sum1 ← Slice.update sum 0#usize i2
    let r := part_back sum1
    ok { self with low := r }
  else
    let i ← string / 2#usize
    let (sum, part_back) ← draw.Room.part self.high i 1#usize
    let i1 ← Slice.index_usize sum 0#usize
    let i2 ← lift (core.num.U64.wrapping_add i1 x)
    let sum1 ← Slice.update sum 0#usize i2
    let r := part_back sum1
    ok { self with high := r }

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::new]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sums.new
  (OWN : Bool) (room : Std.Usize) : Result (draw.Sums OWN) := do
  let p ← draw.Pair.new room
  let i ← lift (UScalar.cast_fromBool .Usize OWN)
  let i1 ← i * room
  let p1 ← draw.Pair.new i1
  ok
    {
      weighed := p,
      plain := p1,
      weight := 0#u32,
      refused := (alloc.vec.Vec.new Std.Usize)
    }

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::add]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sums.add
  {OWN : Bool} (self : draw.Sums OWN) (string : Std.Usize) (x : Std.U64) :
  Result (draw.Sums OWN)
  := do
  let i ← lift (UScalar.cast .U64 self.weight)
  let i1 ← lift (core.num.U64.wrapping_mul x i)
  let p ← draw.Pair.add self.weighed string i1
  if OWN
  then
    let p1 ← draw.Pair.add self.plain string x
    ok { self with weighed := p, plain := p1 }
  else ok { self with weighed := p }

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::mend]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.Sums.mend_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some w =>
    let i ← lanes.word bytes w
    let i1 ← lift (i &&& draw.BOTH)
    let i2 ← lift (core.num.U64.wrapping_add i1 draw.GAP)
    let i3 ← lift (i2 &&& draw.OVER)
    let i4 ← w / 8#usize
    let i5 ← i4 % 16#usize
    let i6 ← i3 >>> i5
    let over1 ← lift («over» ||| i6)
    ok (cont (iter1, over1))

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::mend]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.Sums.mend_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («over» : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => draw.Sums.mend_loop0.body bytes iter1 over1)
    (iter, «over»)

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::mend]: loop body 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.Sums.mend_loop1_loop0.body
  {OWN : Bool} («at» : Std.Usize) (bytes : Slice Std.U8) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : draw.Sums OWN) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (draw.Sums OWN))
    (draw.Sums OWN))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let i ← lanes.word bytes w
    let i1 ← lift (i &&& draw.BOTH)
    let i2 ← 32#usize * half
    let i3 ← i1 >>> i2
    let x ← lift (UScalar.cast .U32 i3)
    let b ← ct.open core.core.marker.CopyBool (x >= mldsa.ring.Q)
    if b
    then
      let i4 ← «at» + w
      let i5 ← 2#usize * i4
      let i6 ← i5 + half
      let i7 ← lift (UScalar.cast .U64 x)
      let i8 ← core.num.U64.wrapping_neg i7
      let self1 ← draw.Sums.add self i6 i8
      let i9 ← «at» + w
      let i10 ← 2#usize * i9
      let i11 ← i10 + half
      let v ← alloc.vec.Vec.push self1.refused i11
      ok (cont (iter1, { self1 with refused := v }))
    else ok (cont (iter1, self))

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::mend]: loop 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.Sums.mend_loop1_loop0
  {OWN : Bool} (iter : core.ops.range.Range Std.Usize) (self : draw.Sums OWN)
  («at» : Std.Usize) (bytes : Slice Std.U8) (half : Std.Usize) :
  Result (draw.Sums OWN)
  := do
  loop
    (fun (iter1, self1) => draw.Sums.mend_loop1_loop0.body «at» bytes half
      iter1 self1)
    (iter, self)

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::mend]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.Sums.mend_loop1.body
  {OWN : Bool} («at» : Std.Usize) (bytes : Slice Std.U8) (self : draw.Sums OWN)
  («over» : Std.U64) :
  Result (ControlFlow ((draw.Sums OWN) × Std.U64) (draw.Sums OWN))
  := do
  if «over» != 0#u64
  then
    let i ← core.num.U64.trailing_zeros «over»
    let bit ← lift (UScalar.cast .Usize i)
    let i1 ← bit % 32#usize
    let i2 ← 23#usize - i1
    let first ← 8#usize * i2
    let half ← bit / 32#usize
    let i3 ← first + 8#usize
    let i4 := Slice.len bytes
    let i5 ← i4 / 8#usize
    let «end» ←
      if i3 < i5
      then first + 8#usize
      else let i6 := Slice.len bytes
           i6 / 8#usize
    let self1 ←
      draw.Sums.mend_loop1_loop0 { start := first, «end» } self «at» bytes half
    let i6 ← «over» - 1#u64
    let over1 ← lift («over» &&& i6)
    ok (cont (self1, over1))
  else ok (done self)

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::mend]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.Sums.mend_loop1
  {OWN : Bool} (self : draw.Sums OWN) («at» : Std.Usize) (bytes : Slice Std.U8)
  («over» : Std.U64) :
  Result (draw.Sums OWN)
  := do
  loop
    (fun (self1, over1) => draw.Sums.mend_loop1.body «at» bytes self1 over1)
    (self, «over»)

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::mend]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sums.mend
  {OWN : Bool} (self : draw.Sums OWN) («at» : Std.Usize) (bytes : Slice Std.U8)
  :
  Result (draw.Sums OWN)
  := do
  let i := Slice.len bytes
  let i1 ← i / 8#usize
  let «over» ← draw.Sums.mend_loop0 { start := 0#usize, «end» := i1 } bytes 0#u64
  let over1 ← ct.open core.marker.CopyU64 «over»
  draw.Sums.mend_loop1 self «at» bytes over1

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::run]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.Sums.run_loop0.body
  (bytes : Slice Std.U8) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × (Slice
    Std.U64) × (Slice Std.U64)) (Std.U64 × (Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», low, high))
  | some w =>
    let i ← lanes.word bytes w
    let both ← lift (i &&& draw.BOTH)
    let i1 ← lift (core.num.U64.wrapping_add both draw.GAP)
    let over1 ← lift («over» ||| i1)
    let i2 ← Slice.index_usize low w
    let i3 ← lift (UScalar.cast .U32 both)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i4 weight)
    let i6 ← lift (core.num.U64.wrapping_add i2 i5)
    let s ← Slice.update low w i6
    let i7 ← Slice.index_usize high w
    let i8 ← both >>> 32#i32
    let i9 ← lift (core.num.U64.wrapping_mul i8 weight)
    let i10 ← lift (core.num.U64.wrapping_add i7 i9)
    let s1 ← Slice.update high w i10
    ok (cont (iter1, over1, s, s1))

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::run]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.Sums.run_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (weight : Std.U64) («over» : Std.U64) (low : Slice Std.U64)
  (high : Slice Std.U64) :
  Result (Std.U64 × (Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, over1, low1, high1) => draw.Sums.run_loop0.body bytes weight
      iter1 over1 low1 high1)
    (iter, «over», low, high)

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::run]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.Sums.run_loop1.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some w =>
    let i ← lanes.word bytes w
    let both ← lift (i &&& draw.BOTH)
    let i1 ← Slice.index_usize low w
    let i2 ← lift (UScalar.cast .U32 both)
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let s ← Slice.update low w i4
    let i5 ← Slice.index_usize high w
    let i6 ← both >>> 32#i32
    let i7 ← lift (core.num.U64.wrapping_add i5 i6)
    let s1 ← Slice.update high w i7
    ok (cont (iter1, s, s1))

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::run]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.Sums.run_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => draw.Sums.run_loop1.body bytes iter1 low1
      high1)
    (iter, low, high)

/-- [seed_engine::draw::{seed_engine::draw::Sums<OWN>}::run]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sums.run
  {OWN : Bool} (self : draw.Sums OWN) («at» : Std.Usize) (bytes : Slice Std.U8)
  :
  Result (draw.Sums OWN)
  := do
  let i := Slice.len bytes
  let n ← i / 8#usize
  let weight ← lift (UScalar.cast .U64 self.weight)
  let (low, part_back) ← draw.Room.part self.weighed.low «at» n
  let (high, part_back1) ← draw.Room.part self.weighed.high «at» n
  let («over», low1, high1) ←
    draw.Sums.run_loop0 { start := 0#usize, «end» := n } bytes weight 0#u64 low
      high
  if OWN
  then
    let (low2, part_back2) ← draw.Room.part self.plain.low «at» n
    let (high2, part_back3) ← draw.Room.part self.plain.high «at» n
    let (low3, high3) ←
      draw.Sums.run_loop1 { start := 0#usize, «end» := n } bytes low2 high2
    let i1 ← lift («over» &&& draw.OVER)
    let b ← ct.open core.core.marker.CopyBool (i1 != 0#u64)
    if b
    then
      let r := part_back low1
      let r1 := part_back1 high1
      let r2 := part_back2 low3
      let r3 := part_back3 high3
      draw.Sums.mend
        {
          self
            with
            weighed := { low := r, high := r1 },
            plain := { low := r2, high := r3 }
        } «at» bytes
    else
      let r := part_back low1
      let r1 := part_back1 high1
      let r2 := part_back2 low3
      let r3 := part_back3 high3
      ok
        {
          self
            with
            weighed := { low := r, high := r1 },
            plain := { low := r2, high := r3 }
        }
  else
    let i1 ← lift («over» &&& draw.OVER)
    let b ← ct.open core.core.marker.CopyBool (i1 != 0#u64)
    if b
    then
      let r := part_back low1
      let r1 := part_back1 high1
      draw.Sums.mend { self with weighed := { low := r, high := r1 } } «at»
        bytes
    else
      let r := part_back low1
      let r1 := part_back1 high1
      ok { self with weighed := { low := r, high := r1 } }

/-- [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sums<OWN>}::take]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.Sums.Insts.Seed_engineExtSink.take_loop.body
  {OWN : Bool} («at» : Std.Usize) (bytes : Slice Std.U8) (self : draw.Sums OWN)
  (done1 : Std.Usize) :
  Result (ControlFlow ((draw.Sums OWN) × Std.Usize) ((draw.Sums OWN) ×
    Std.Usize))
  := do
  let i ← done1 + draw.RUN
  let i1 := Slice.len bytes
  let i2 ← i1 / 8#usize
  if i < i2
  then
    let i3 ← 2#usize * «at»
    let i4 ← i3 + done1
    let i5 ← 8#usize * done1
    let i6 ← done1 + draw.RUN
    let i7 ← 8#usize * i6
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i5, «end» := i7 }
    let self1 ← draw.Sums.run self i4 s
    let done2 ← done1 + draw.RUN
    ok (cont (self1, done2))
  else ok (done (self, done1))

/-- [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sums<OWN>}::take]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.Sums.Insts.Seed_engineExtSink.take_loop
  {OWN : Bool} (self : draw.Sums OWN) («at» : Std.Usize) (bytes : Slice Std.U8)
  (done1 : Std.Usize) :
  Result ((draw.Sums OWN) × Std.Usize)
  := do
  loop
    (fun (self1, done2) => draw.Sums.Insts.Seed_engineExtSink.take_loop.body
      «at» bytes self1 done2)
    (self, done1)

/-- [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sums<OWN>}::take]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sums.Insts.Seed_engineExtSink.take
  {OWN : Bool} (self : draw.Sums OWN) («at» : Std.Usize) (bytes : Slice Std.U8)
  :
  Result (draw.Sums OWN)
  := do
  let (self1, done1) ←
    draw.Sums.Insts.Seed_engineExtSink.take_loop self «at» bytes 0#usize
  let i ← 2#usize * «at»
  let i1 ← i + done1
  let i2 ← 8#usize * done1
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := i2 }
  draw.Sums.run self1 i1 s

/-- Trait implementation: [seed_engine::draw::{impl seed_engine::ext::Sink for seed_engine::draw::Sums<OWN>}]
    Source: 'seed-engine/src/draw.rs' -/
@[reducible]
def _root_.seed_engine.draw.Sums.Insts.Seed_engineExtSink (OWN : Bool) : ext.Sink (draw.Sums OWN)
  := {
  take := draw.Sums.Insts.Seed_engineExtSink.take
}

/-- [seed_engine::draw::{impl seed_engine::long::Strings for seed_engine::draw::Sums<OWN>}::replace]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sums.Insts.Seed_engineLongStrings.replace
  {OWN : Bool} (self : draw.Sums OWN) (i : Std.Usize) (x : Std.U32) :
  Result (draw.Sums OWN)
  := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.refused i
  let i2 ← lift (UScalar.cast .U64 x)
  draw.Sums.add self i1 i2

/-- [seed_engine::draw::{impl seed_engine::long::Strings for seed_engine::draw::Sums<OWN>}::refused]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Sums.Insts.Seed_engineLongStrings.refused
  {OWN : Bool} (self : draw.Sums OWN) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.refused)

/-- [seed_engine::draw::{impl seed_engine::long::Strings for seed_engine::draw::Sums<OWN>}::SHORT]
    Source: 'seed-engine/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.draw.Sums.Insts.Seed_engineLongStrings.SHORT (OWN : Bool) : Bool := false

/-- Trait implementation: [seed_engine::draw::{impl seed_engine::long::Strings for seed_engine::draw::Sums<OWN>}]
    Source: 'seed-engine/src/draw.rs' -/
@[reducible]
def _root_.seed_engine.draw.Sums.Insts.Seed_engineLongStrings (OWN : Bool) : long.Strings
  (draw.Sums OWN) := {
  SHORT := ok (draw.Sums.Insts.Seed_engineLongStrings.SHORT OWN)
  extSinkInst := draw.Sums.Insts.Seed_engineExtSink OWN
  refused := draw.Sums.Insts.Seed_engineLongStrings.refused
  replace := draw.Sums.Insts.Seed_engineLongStrings.replace
}

/-- [seed_engine::draw::fold]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.fold_loop.body
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U32)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Slice Std.U64) × (Slice Std.U64)) ((Slice Std.U32) × (Slice Std.U64) ×
    (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plane, low, high))
  | some w =>
    let i ← 2#usize * w
    let i1 ← Slice.index_usize plane i
    let i2 ← Slice.index_usize low w
    let i3 ← draw.reduce i2
    let i4 ← mldsa.ring.add i1 i3
    let i5 ← 2#usize * w
    let plane1 ← Slice.update plane i5 i4
    let i6 ← 2#usize * w
    let i7 ← i6 + 1#usize
    let i8 ← Slice.index_usize plane1 i7
    let i9 ← Slice.index_usize high w
    let i10 ← draw.reduce i9
    let i11 ← mldsa.ring.add i8 i10
    let i12 ← 2#usize * w
    let i13 ← i12 + 1#usize
    let s ← Slice.update plane1 i13 i11
    let s1 ← Slice.update low w 0#u64
    let s2 ← Slice.update high w 0#u64
    ok (cont (iter1, s, s1, s2))

/-- [seed_engine::draw::fold]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.fold_loop
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U32)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U32) × (Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, plane1, low1, high1) => draw.fold_loop.body iter1 plane1 low1
      high1)
    (iter, plane, low, high)

/-- [seed_engine::draw::fold]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.fold
  (plane : Slice Std.U32) (sums : draw.Pair) (count : Std.Usize) :
  Result ((Slice Std.U32) × draw.Pair)
  := do
  let i ← 2#usize * count
  let (plane1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) plane
      { «end» := i }
  let (low, part_back) ← draw.Room.part sums.low 0#usize count
  let (high, part_back1) ← draw.Room.part sums.high 0#usize count
  let (plane2, low1, high1) ←
    draw.fold_loop { start := 0#usize, «end» := count } plane1 low high
  let plane3 := index_mut_back plane2
  let r := part_back low1
  let r1 := part_back1 high1
  ok (plane3, { low := r, high := r1 })

/-- [seed_engine::draw::strings]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.strings_loop0_loop0.body
  {OWN : Bool} (streams : Slice (Array Std.U8 64#usize)) (i : Std.Usize)
  (held : Slice draw.Held) (room : Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (reader : long.Reader) (sums : draw.Sums OWN) (run1 : alloc.vec.Vec Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × long.Reader ×
    (draw.Sums OWN) × (alloc.vec.Vec Std.U32)) (long.Reader × (draw.Sums OWN) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reader, sums, run1))
  | some i1 =>
    let h ← Slice.index_usize held i1
    let v ← alloc.vec.Vec.clear Global sums.refused
    let h1 ← Slice.index_usize held i1
    let a ← Slice.index_usize streams h1.at
    let i2 ← i + «from»
    let i3 ← «to» - «from»
    let (reader1, sums1) ←
      long.Reader.pour_strings (draw.Sums.Insts.Seed_engineLongStrings OWN)
        reader a i2 i3 { sums with weight := h.residue, refused := v }
    let i4 ← i1 + 1#usize
    let i5 ← draw.SPAN
    let i6 ← i4 % i5
    if i6 = 0#usize
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut run1)
      let i7 ← «to» - «from»
      let i8 ← 2#usize * i7
      let (s1, p) ← draw.fold s sums1.weighed i8
      if OWN
      then
        let run2 := deref_mut_back s1
        let i9 ← 2#usize * room
        let (s2, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) run2
            { start := i9 }
        let i10 ← «to» - «from»
        let i11 ← 2#usize * i10
        let (s3, p1) ← draw.fold s2 sums1.plain i11
        let run3 := index_mut_back s3
        ok (cont (iter1, reader1, { sums1 with weighed := p, plain := p1 },
          run3))
      else
        let run2 := deref_mut_back s1
        ok (cont (iter1, reader1, { sums1 with weighed := p }, run2))
    else
      let i7 ← i1 + 1#usize
      let i8 := Slice.len held
      if i7 = i8
      then
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut run1)
        let i9 ← «to» - «from»
        let i10 ← 2#usize * i9
        let (s1, p) ← draw.fold s sums1.weighed i10
        if OWN
        then
          let run2 := deref_mut_back s1
          let i11 ← 2#usize * room
          let (s2, index_mut_back) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) run2
              { start := i11 }
          let i12 ← «to» - «from»
          let i13 ← 2#usize * i12
          let (s3, p1) ← draw.fold s2 sums1.plain i13
          let run3 := index_mut_back s3
          ok (cont (iter1, reader1, { sums1 with weighed := p, plain := p1 },
            run3))
        else
          let run2 := deref_mut_back s1
          ok (cont (iter1, reader1, { sums1 with weighed := p }, run2))
      else ok (cont (iter1, reader1, sums1, run1))

/-- [seed_engine::draw::strings]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.strings_loop0_loop0
  {OWN : Bool} (iter : core.ops.range.Range Std.Usize) (reader : long.Reader)
  (streams : Slice (Array Std.U8 64#usize)) (i : Std.Usize)
  (held : Slice draw.Held) (room : Std.Usize) (sums : draw.Sums OWN)
  (run1 : alloc.vec.Vec Std.U32) («from» : Std.Usize) («to» : Std.Usize) :
  Result (long.Reader × (draw.Sums OWN) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, reader1, sums1, run2) => draw.strings_loop0_loop0.body streams
      i held room «from» «to» iter1 reader1 sums1 run2)
    (iter, reader, sums, run1)

/-- [seed_engine::draw::strings]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.strings_loop0.body
  {OWN : Bool} (streams : Slice (Array Std.U8 64#usize)) (u : program.Use)
  (f : program.Family) (u1 : program.Unit) (i : Std.Usize) (i1 : Std.U32)
  (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize) (b : Bool)
  (i2 : Std.Usize) (i3 : Std.Usize) (held : Slice draw.Held)
  (blocks : Std.Usize) (chunk : Std.Usize) (room : Std.Usize)
  (reader : long.Reader) (parts : Slice (draw.Part Std.U32))
  (sums : draw.Sums OWN) (run1 : alloc.vec.Vec Std.U32) («from» : Std.Usize)
  (next : Std.Usize) :
  Result (ControlFlow (long.Reader × (Slice (draw.Part Std.U32)) × (draw.Sums
    OWN) × (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize) (long.Reader ×
    (Slice (draw.Part Std.U32)) × (alloc.vec.Vec Std.U32)))
  := do
  if «from» < blocks
  then
    let «to» ←
      draw.run_end chunk
        {
          stream := u,
          family := f,
          unit := u1,
          slot := i,
          also := i1,
          «name» := p,
          copy := o,
          apart := b,
          len := i2,
          start := i3
        } «from» blocks
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut run1)
    let s1 ← core.slice.Slice.fill core.clone.CloneU32 s 0#u32
    let i4 := Slice.len held
    let run2 := deref_mut_back s1
    let (reader1, sums1, run3) ←
      draw.strings_loop0_loop0 { start := 0#usize, «end» := i4 } reader streams
        i3 held room sums run2 «from» «to»
    let s2 := alloc.vec.Vec.deref run3
    let i5 ← 2#usize * room
    let i6 ← 4#usize * «from»
    let i7 ← «to» - «from»
    let i8 ← 4#usize * i7
    let (next1, parts1) ←
      draw.spread core.marker.CopyU32 parts next s2 (1#usize, i5) i6 i8
    ok (cont (reader1, parts1, sums1, run3, «to», next1))
  else ok (done (reader, parts, run1))

/-- [seed_engine::draw::strings]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.strings_loop0
  {OWN : Bool} (reader : long.Reader) (streams : Slice (Array Std.U8 64#usize))
  (u : program.Use) (f : program.Family) (u1 : program.Unit) (i : Std.Usize)
  (i1 : Std.U32) (p : (Std.Usize × Std.Usize)) (o : Option Std.Usize)
  (b : Bool) (i2 : Std.Usize) (i3 : Std.Usize) (held : Slice draw.Held)
  (parts : Slice (draw.Part Std.U32)) (blocks : Std.Usize) (chunk : Std.Usize)
  (room : Std.Usize) (sums : draw.Sums OWN) (run1 : alloc.vec.Vec Std.U32)
  («from» : Std.Usize) (next : Std.Usize) :
  Result (long.Reader × (Slice (draw.Part Std.U32)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (reader1, parts1, sums1, run2, from1, next1) =>
      draw.strings_loop0.body streams u f u1 i i1 p o b i2 i3 held blocks chunk
      room reader1 parts1 sums1 run2 from1 next1)
    (reader, parts, sums, run1, «from», next)

/-- [seed_engine::draw::strings]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.strings
  (OWN : Bool) (reader : long.Reader) (streams : Slice (Array Std.U8 64#usize))
  (region : program.Region) (held : Slice draw.Held)
  (parts : Slice (draw.Part Std.U32)) :
  Result (long.Reader × (Slice (draw.Part Std.U32)))
  := do
  let blocks ← core.num.Usize.div_ceil region.len 4#usize
  let chunk ← long.Reader.chunk reader true
  let room ← if blocks < chunk
             then 2#usize * blocks
             else 2#usize * chunk
  let sums ← draw.Sums.new OWN room
  let i ← 4#usize * room
  let run1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (reader1, parts1, run2) ←
    draw.strings_loop0 reader streams region.stream region.family region.unit
      region.slot region.also region.name region.copy region.apart region.len
      region.start held parts blocks chunk room sums run1 0#usize 0#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) run2
  ok (reader1, parts1)

/-- [seed_engine::draw::any_strings]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.any_strings
  (reader : long.Reader) (streams : Slice (Array Std.U8 64#usize))
  (region : program.Region) (held : Slice draw.Held) (own : Bool)
  (parts : Slice (draw.Part Std.U32)) :
  Result (long.Reader × (Slice (draw.Part Std.U32)))
  := do
  let b ←
    program.Unit.Insts.CoreCmpPartialEqUnit.eq region.unit program.Unit.Short
  if b
  then draw.tens.strings reader streams region held own parts
  else
    if own
    then draw.strings true reader streams region held parts
    else draw.strings false reader streams region held parts

/-- [seed_engine::draw::family]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.family_loop.body
  (all : Slice draw.Held) (region : program.Region)
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec draw.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Held)) (alloc.vec.Vec draw.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    let h ← Slice.index_usize all i
    let b ← program.Family.holds region.family h.set
    if b
    then
      let h1 ← Slice.index_usize all i
      let held1 ← alloc.vec.Vec.push held h1
      ok (cont (iter1, held1))
    else ok (cont (iter1, held))

/-- [seed_engine::draw::family]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.family_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice draw.Held)
  (region : program.Region) (held : alloc.vec.Vec draw.Held) :
  Result (alloc.vec.Vec draw.Held)
  := do
  loop
    (fun (iter1, held1) => draw.family_loop.body all region iter1 held1)
    (iter, held)

/-- [seed_engine::draw::family]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.family
  (all : Slice draw.Held) (region : program.Region) :
  Result (alloc.vec.Vec draw.Held)
  := do
  let i := Slice.len all
  let held := alloc.vec.Vec.with_capacity draw.Held i
  let i1 := Slice.len all
  draw.family_loop { start := 0#usize, «end» := i1 } all region held

/-- [seed_engine::draw::plain]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.plain (region : program.Region) : Result Bool := do
  match region.unit with
  | program.Unit.Word => ok true
  | program.Unit.String => ok true
  | program.Unit.Number _ => ok false
  | program.Unit.Up => ok false
  | program.Unit.Prime => ok false
  | program.Unit.Down => ok false
  | program.Unit.Small => ok false
  | program.Unit.Short => ok true
  | program.Unit.Large => ok false

/-- [seed_engine::draw::draw_slot]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_slot_loop.body
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (t2 : keys.Terms) (p : program.Parties) (v5 : alloc.vec.Vec program.Node)
  (v6 : alloc.vec.Vec program.Step) (v7 : alloc.vec.Vec program.Shown)
  (v8 : alloc.vec.Vec program.Line) (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o2 : Option program.Link) (i3 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (wires : Slice (alloc.vec.Vec Std.Usize)) (slot : Std.Usize)
  (streams : Slice (Array Std.U8 64#usize)) (m : Std.Usize)
  (all : alloc.vec.Vec draw.Held) (iter : core.ops.range.Range Std.Usize)
  (reader : long.Reader) (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × long.Reader ×
    store.Store) (long.Reader × store.Store))
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done (reader, store1))
  | some r =>
    let region ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v9 r
    let v16 ← Slice.index_usize wires r
    let b2 ← alloc.vec.Vec.is_empty Global v16
    if b2
    then ok (cont (iter1, reader, store1))
    else
      if region.slot = slot
      then
        let b3 ← draw.plain region
        if b3
        then
          let s := alloc.vec.Vec.deref all
          let held ← draw.family s region
          let own ←
            draw.knows
              {
                terms := t,
                me := i,
                «name» := a,
                pairs := v,
                sets := v1,
                seeds := v2,
                crews := v3,
                covers := v4,
                tag := t1,
                origin := o,
                salt := a1,
                «seal» := o1
              } region
          let b4 ←
            core.cmp.PartialEq.ne.trait_default
              program.Unit.Insts.CoreCmpPartialEqUnit region.unit
              program.Unit.Word
          if b4
          then
            let v17 ← Slice.index_usize wires r
            let s1 := alloc.vec.Vec.deref v17
            let parts ←
              draw.parts core.marker.CopyU32 core.default.DefaultU32
                {
                  terms := t2,
                  parties := p,
                  nodes := v5,
                  steps := v6,
                  publics := v7,
                  lines := v8,
                  regions := v9,
                  ties := v10,
                  numbers := v11,
                  factors := v12,
                  factors_ready := i1,
                  own_wires := i2,
                  link := o2,
                  weighed := i3,
                  folds := v13,
                  run := b,
                  checks := v14,
                  covered := b1,
                  rounds := v15,
                  firm := o3,
                  seals := o4
                } s1 false 1#usize own
            let s2 := alloc.vec.Vec.deref held
            let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts)
            let (reader1, s4) ←
              draw.any_strings reader streams region s2 own s3
            let parts1 := deref_mut_back s4
            let store2 ←
              draw.keep_residues
                {
                  terms := t2,
                  parties := p,
                  nodes := v5,
                  steps := v6,
                  publics := v7,
                  lines := v8,
                  regions := v9,
                  ties := v10,
                  numbers := v11,
                  factors := v12,
                  factors_ready := i1,
                  own_wires := i2,
                  link := o2,
                  weighed := i3,
                  folds := v13,
                  run := b,
                  checks := v14,
                  covered := b1,
                  rounds := v15,
                  firm := o3,
                  seals := o4
                } parts1 own store1
            ok (cont (iter1, reader1, store2))
          else
            let v17 ← Slice.index_usize wires r
            let s1 := alloc.vec.Vec.deref v17
            let parts ←
              draw.parts core.marker.CopyU64 core.default.DefaultU64
                {
                  terms := t2,
                  parties := p,
                  nodes := v5,
                  steps := v6,
                  publics := v7,
                  lines := v8,
                  regions := v9,
                  ties := v10,
                  numbers := v11,
                  factors := v12,
                  factors_ready := i1,
                  own_wires := i2,
                  link := o2,
                  weighed := i3,
                  folds := v13,
                  run := b,
                  checks := v14,
                  covered := b1,
                  rounds := v15,
                  firm := o3,
                  seals := o4
                } s1 false m own
            let s2 := alloc.vec.Vec.deref held
            let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts)
            let (reader1, s4) ← draw.words m reader streams region s2 s3
            let parts1 := deref_mut_back s4
            let store2 ←
              draw.keep_words
                {
                  terms := t2,
                  parties := p,
                  nodes := v5,
                  steps := v6,
                  publics := v7,
                  lines := v8,
                  regions := v9,
                  ties := v10,
                  numbers := v11,
                  factors := v12,
                  factors_ready := i1,
                  own_wires := i2,
                  link := o2,
                  weighed := i3,
                  folds := v13,
                  run := b,
                  checks := v14,
                  covered := b1,
                  rounds := v15,
                  firm := o3,
                  seals := o4
                } parts1 own store1
            ok (cont (iter1, reader1, store2))
        else ok (cont (iter1, reader, store1))
      else ok (cont (iter1, reader, store1))

/-- [seed_engine::draw::draw_slot]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_slot_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (t2 : keys.Terms) (p : program.Parties)
  (v5 : alloc.vec.Vec program.Node) (v6 : alloc.vec.Vec program.Step)
  (v7 : alloc.vec.Vec program.Shown) (v8 : alloc.vec.Vec program.Line)
  (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (o2 : Option program.Link) (i3 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (wires : Slice (alloc.vec.Vec Std.Usize)) (slot : Std.Usize)
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (store1 : store.Store) (m : Std.Usize) (all : alloc.vec.Vec draw.Held) :
  Result (long.Reader × store.Store)
  := do
  loop
    (fun (iter1, reader1, store2) => draw.draw_slot_loop.body t i a v v1 v2 v3
      v4 t1 o a1 o1 t2 p v5 v6 v7 v8 v9 v10 v11 v12 i1 i2 o2 i3 v13 b v14 b1
      v15 o3 o4 wires slot streams m all iter1 reader1 store2)
    (iter, reader, store1)

/-- [seed_engine::draw::draw_slot]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.draw_slot
  (keys1 : keys.Keys) (plan : program.Plan)
  (wires : Slice (alloc.vec.Vec Std.Usize)) (slot : Std.Usize)
  (streams : Slice (Array Std.U8 64#usize)) (reader : long.Reader)
  (store1 : store.Store) :
  Result (long.Reader × store.Store)
  := do
  let s ← keys.Terms.small keys1.terms
  let all ← draw.order keys1 slot
  let i := alloc.vec.Vec.len plan.regions
  draw.draw_slot_loop { start := 0#usize, «end» := i } keys1.terms keys1.me
    keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews keys1.covers
    keys1.tag keys1.origin keys1.salt keys1.seal plan.terms plan.parties
    plan.nodes plan.steps plan.publics plan.lines plan.regions plan.ties
    plan.numbers plan.factors plan.factors_ready plan.own_wires plan.link
    plan.weighed plan.folds plan.run plan.checks plan.covered plan.rounds
    plan.firm plan.seals wires slot streams reader store1 s.m all

/-- [seed_engine::draw::draw_all]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop0.body
  (v : alloc.vec.Vec program.Node) (these : Slice Bool)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some wire1 =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v wire1
    match n.op with
    | program.Op.Drawn r _ =>
      let b ← Slice.index_usize these r
      if b
      then
        let (v1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) wires r
        let v2 ← alloc.vec.Vec.push v1 wire1
        let wires1 := index_mut_back v2
        ok (cont (iter1, wires1))
      else ok (cont (iter1, wires))
    | program.Op.Second r _ =>
      let b ← Slice.index_usize these r
      if b
      then
        let (v1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) wires r
        let v2 ← alloc.vec.Vec.push v1 wire1
        let wires1 := index_mut_back v2
        ok (cont (iter1, wires1))
      else ok (cont (iter1, wires))
    | program.Op.Low _ => ok (cont (iter1, wires))
    | program.Op.Sum _ _ => ok (cont (iter1, wires))
    | program.Op.Given => ok (cont (iter1, wires))
    | program.Op.OfSet _ => ok (cont (iter1, wires))
    | program.Op.Shown => ok (cont (iter1, wires))
    | program.Op.Xor _ _ => ok (cont (iter1, wires))
    | program.Op.Not _ => ok (cont (iter1, wires))
    | program.Op.And _ _ => ok (cont (iter1, wires))
    | program.Op.Flip _ _ => ok (cont (iter1, wires))
    | program.Op.Concat _ => ok (cont (iter1, wires))
    | program.Op.Pick _ _ => ok (cont (iter1, wires))
    | program.Op.Zero => ok (cont (iter1, wires))

/-- [seed_engine::draw::draw_all]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (these : Slice Bool) (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, wires1) => draw.draw_all_loop0.body v these iter1 wires1)
    (iter, wires)

/-- [seed_engine::draw::draw_all]: loop body 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop1_loop0.body
  (v : alloc.vec.Vec program.Region) (rest : alloc.vec.Vec Bool)
  (slot : Std.Usize) (iter : core.ops.range.Range Std.Usize) (used : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done used)
  | some r =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest r
    let (iter2, b1) ←
      if b
      then
        do
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Region) v r
        let b2 : Bool ←
          if r1.slot = slot
          then
            do
            let r2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Region) v r
            draw.plain r2
          else ok false
        ok (iter1, b2)
      else ok (iter1, false)
    ok (cont (iter2, used || b1))

/-- [seed_engine::draw::draw_all]: loop 2:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (rest : alloc.vec.Vec Bool) (slot : Std.Usize) (used : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, used1) => draw.draw_all_loop1_loop0.body v rest slot iter1
      used1)
    (iter, used)

/-- [seed_engine::draw::draw_all]: loop body 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : keys.Tag) (o : keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge) (t1 : keys.Terms)
  (p : program.Parties) (v5 : alloc.vec.Vec program.Node)
  (v6 : alloc.vec.Vec program.Step) (v7 : alloc.vec.Vec program.Shown)
  (v8 : alloc.vec.Vec program.Line) (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    long.Reader) (store.Store × long.Reader))
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done (store1, reader))
  | some slot =>
    let i7 := alloc.vec.Vec.len v9
    let used ←
      draw.draw_all_loop1_loop0 { start := 0#usize, «end» := i7 } v9 rest slot
        false
    if used
    then
      let s := alloc.vec.Vec.deref wires
      let s1 := alloc.vec.Vec.deref streams
      let (reader1, store2) ←
        draw.draw_slot
          {
            terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
            me := i3,
            «name» := a1,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t,
            origin := o,
            salt := a2,
            «seal» := o1
          }
          {
            terms := t1,
            parties := p,
            nodes := v5,
            steps := v6,
            publics := v7,
            lines := v8,
            regions := v9,
            ties := v10,
            numbers := v11,
            factors := v12,
            factors_ready := i4,
            own_wires := i5,
            link := o2,
            weighed := i6,
            folds := v13,
            run := b,
            checks := v14,
            covered := b1,
            rounds := v15,
            firm := o3,
            seals := o4
          } s slot s1 reader store1
      ok (cont (iter1, store2, reader1))
    else ok (cont (iter1, store1, reader))

/-- [seed_engine::draw::draw_all]: loop 1:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (t1 : keys.Terms) (p : program.Parties)
  (v5 : alloc.vec.Vec program.Node) (v6 : alloc.vec.Vec program.Step)
  (v7 : alloc.vec.Vec program.Shown) (v8 : alloc.vec.Vec program.Line)
  (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (store1 : store.Store) (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (reader : long.Reader) (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (rest : alloc.vec.Vec Bool) :
  Result (store.Store × long.Reader)
  := do
  loop
    (fun (iter1, store2, reader1) => draw.draw_all_loop1.body i i1 a l i2 i3 a1
      v v1 v2 v3 v4 t o a2 o1 t1 p v5 v6 v7 v8 v9 v10 v11 v12 i4 i5 o2 i6 v13 b
      v14 b1 v15 o3 o4 streams wires rest iter1 store2 reader1)
    (iter, store1, reader)

/-- [seed_engine::draw::draw_all]: loop body 3:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : keys.Tag) (o : keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge) (t1 : keys.Terms)
  (p : program.Parties) (v5 : alloc.vec.Vec program.Node)
  (v6 : alloc.vec.Vec program.Step) (v7 : alloc.vec.Vec program.Shown)
  (v8 : alloc.vec.Vec program.Line) (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    long.Reader) store.Store)
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done store1)
  | some r =>
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest r
    if b2
    then
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Region) v9 r
      let b3 ←
        program.Unit.Insts.CoreCmpPartialEqUnit.eq r1.unit program.Unit.Large
      if b3
      then
        let v16 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) wires r
        let s := alloc.vec.Vec.deref v16
        let s1 := alloc.vec.Vec.deref streams
        let (reader1, store2) ←
          draw.large.draw
            {
              terms :=
                { n := i, f := i1, holders := a, long := l, slots := i2 },
              me := i3,
              «name» := a1,
              pairs := v,
              sets := v1,
              seeds := v2,
              crews := v3,
              covers := v4,
              tag := t,
              origin := o,
              salt := a2,
              «seal» := o1
            }
            {
              terms := t1,
              parties := p,
              nodes := v5,
              steps := v6,
              publics := v7,
              lines := v8,
              regions := v9,
              ties := v10,
              numbers := v11,
              factors := v12,
              factors_ready := i4,
              own_wires := i5,
              link := o2,
              weighed := i6,
              folds := v13,
              run := b,
              checks := v14,
              covered := b1,
              rounds := v15,
              firm := o3,
              seals := o4
            } (r, s) s1 reader store1
        ok (cont (iter1, store2, reader1))
      else
        let b4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest
            r
        if b4
        then
          let r2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Region) v9 r
          let b5 ← draw.plain r2
          if b5
          then ok (cont (iter1, store1, reader))
          else
            let r3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Region) v9 r
            let b6 := core.option.Option.is_none r3.copy
            if b6
            then
              let s := alloc.vec.Vec.deref wires
              let s1 := alloc.vec.Vec.deref streams
              let (reader1, store2) ←
                draw.numbers.draw
                  {
                    terms :=
                      { n := i, f := i1, holders := a, long := l, slots := i2 },
                    me := i3,
                    «name» := a1,
                    pairs := v,
                    sets := v1,
                    seeds := v2,
                    crews := v3,
                    covers := v4,
                    tag := t,
                    origin := o,
                    salt := a2,
                    «seal» := o1
                  }
                  {
                    terms := t1,
                    parties := p,
                    nodes := v5,
                    steps := v6,
                    publics := v7,
                    lines := v8,
                    regions := v9,
                    ties := v10,
                    numbers := v11,
                    factors := v12,
                    factors_ready := i4,
                    own_wires := i5,
                    link := o2,
                    weighed := i6,
                    folds := v13,
                    run := b,
                    checks := v14,
                    covered := b1,
                    rounds := v15,
                    firm := o3,
                    seals := o4
                  } (r, s) s1 reader store1
              ok (cont (iter1, store2, reader1))
            else ok (cont (iter1, store1, reader))
        else ok (cont (iter1, store1, reader))
    else
      let b3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest r
      if b3
      then
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Region) v9 r
        let b4 ← draw.plain r1
        if b4
        then ok (cont (iter1, store1, reader))
        else
          let r2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Region) v9 r
          let b5 := core.option.Option.is_none r2.copy
          if b5
          then
            let s := alloc.vec.Vec.deref wires
            let s1 := alloc.vec.Vec.deref streams
            let (reader1, store2) ←
              draw.numbers.draw
                {
                  terms :=
                    { n := i, f := i1, holders := a, long := l, slots := i2 },
                  me := i3,
                  «name» := a1,
                  pairs := v,
                  sets := v1,
                  seeds := v2,
                  crews := v3,
                  covers := v4,
                  tag := t,
                  origin := o,
                  salt := a2,
                  «seal» := o1
                }
                {
                  terms := t1,
                  parties := p,
                  nodes := v5,
                  steps := v6,
                  publics := v7,
                  lines := v8,
                  regions := v9,
                  ties := v10,
                  numbers := v11,
                  factors := v12,
                  factors_ready := i4,
                  own_wires := i5,
                  link := o2,
                  weighed := i6,
                  folds := v13,
                  run := b,
                  checks := v14,
                  covered := b1,
                  rounds := v15,
                  firm := o3,
                  seals := o4
                } (r, s) s1 reader store1
            ok (cont (iter1, store2, reader1))
          else ok (cont (iter1, store1, reader))
      else ok (cont (iter1, store1, reader))

/-- [seed_engine::draw::draw_all]: loop 3:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (t1 : keys.Terms) (p : program.Parties)
  (v5 : alloc.vec.Vec program.Node) (v6 : alloc.vec.Vec program.Step)
  (v7 : alloc.vec.Vec program.Shown) (v8 : alloc.vec.Vec program.Line)
  (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (store1 : store.Store) (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (reader : long.Reader) (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (rest : alloc.vec.Vec Bool) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2, reader1) => draw.draw_all_loop2.body i i1 a l i2 i3 a1
      v v1 v2 v3 v4 t o a2 o1 t1 p v5 v6 v7 v8 v9 v10 v11 v12 i4 i5 o2 i6 v13 b
      v14 b1 v15 o3 o4 streams wires rest iter1 store2 reader1)
    (iter, store1, reader)

/-- [seed_engine::draw::draw_all]: loop body 4:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop3.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, rest))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) rest
        i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (v1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) wires i2
    let v2 ← alloc.vec.Vec.clear Global v1
    let wires1 := index_mut_back1 v2
    let rest1 := index_mut_back false
    ok (cont (iter1, wires1, rest1))

/-- [seed_engine::draw::draw_all]: loop 4:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop3
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v : alloc.vec.Vec Std.Usize) (rest : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, wires1, rest1) => draw.draw_all_loop3.body v iter1 wires1
      rest1)
    (iter, wires, rest)

/-- [seed_engine::draw::draw_all]: loop body 6:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop4_loop0.body
  (v : alloc.vec.Vec program.Region) (rest : alloc.vec.Vec Bool)
  (slot : Std.Usize) (iter : core.ops.range.Range Std.Usize) (used : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done used)
  | some r =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest r
    let (iter2, b1) ←
      if b
      then
        do
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Region) v r
        let b2 : Bool ←
          if r1.slot = slot
          then
            do
            let r2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Region) v r
            draw.plain r2
          else ok false
        ok (iter1, b2)
      else ok (iter1, false)
    ok (cont (iter2, used || b1))

/-- [seed_engine::draw::draw_all]: loop 6:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (rest : alloc.vec.Vec Bool) (slot : Std.Usize) (used : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, used1) => draw.draw_all_loop4_loop0.body v rest slot iter1
      used1)
    (iter, used)

/-- [seed_engine::draw::draw_all]: loop body 5:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop4.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : keys.Tag) (o : keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge) (t1 : keys.Terms)
  (p : program.Parties) (v5 : alloc.vec.Vec program.Node)
  (v6 : alloc.vec.Vec program.Step) (v7 : alloc.vec.Vec program.Shown)
  (v8 : alloc.vec.Vec program.Line) (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    long.Reader) (store.Store × long.Reader))
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done (store1, reader))
  | some slot =>
    let i7 := alloc.vec.Vec.len v9
    let used ←
      draw.draw_all_loop4_loop0 { start := 0#usize, «end» := i7 } v9 rest slot
        false
    if used
    then
      let s := alloc.vec.Vec.deref wires
      let s1 := alloc.vec.Vec.deref streams
      let (reader1, store2) ←
        draw.draw_slot
          {
            terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
            me := i3,
            «name» := a1,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t,
            origin := o,
            salt := a2,
            «seal» := o1
          }
          {
            terms := t1,
            parties := p,
            nodes := v5,
            steps := v6,
            publics := v7,
            lines := v8,
            regions := v9,
            ties := v10,
            numbers := v11,
            factors := v12,
            factors_ready := i4,
            own_wires := i5,
            link := o2,
            weighed := i6,
            folds := v13,
            run := b,
            checks := v14,
            covered := b1,
            rounds := v15,
            firm := o3,
            seals := o4
          } s slot s1 reader store1
      ok (cont (iter1, store2, reader1))
    else ok (cont (iter1, store1, reader))

/-- [seed_engine::draw::draw_all]: loop 5:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop4
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (t1 : keys.Terms) (p : program.Parties)
  (v5 : alloc.vec.Vec program.Node) (v6 : alloc.vec.Vec program.Step)
  (v7 : alloc.vec.Vec program.Shown) (v8 : alloc.vec.Vec program.Line)
  (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (store1 : store.Store) (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (reader : long.Reader) (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (rest : alloc.vec.Vec Bool) :
  Result (store.Store × long.Reader)
  := do
  loop
    (fun (iter1, store2, reader1) => draw.draw_all_loop4.body i i1 a l i2 i3 a1
      v v1 v2 v3 v4 t o a2 o1 t1 p v5 v6 v7 v8 v9 v10 v11 v12 i4 i5 o2 i6 v13 b
      v14 b1 v15 o3 o4 streams wires rest iter1 store2 reader1)
    (iter, store1, reader)

/-- [seed_engine::draw::draw_all]: loop body 7:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_all_loop5.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : keys.Tag) (o : keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge) (t1 : keys.Terms)
  (p : program.Parties) (v5 : alloc.vec.Vec program.Node)
  (v6 : alloc.vec.Vec program.Step) (v7 : alloc.vec.Vec program.Shown)
  (v8 : alloc.vec.Vec program.Line) (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (reader : long.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    long.Reader) store.Store)
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done store1)
  | some r =>
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest r
    if b2
    then
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Region) v9 r
      let b3 ←
        program.Unit.Insts.CoreCmpPartialEqUnit.eq r1.unit program.Unit.Large
      if b3
      then
        let v16 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) wires r
        let s := alloc.vec.Vec.deref v16
        let s1 := alloc.vec.Vec.deref streams
        let (reader1, store2) ←
          draw.large.draw
            {
              terms :=
                { n := i, f := i1, holders := a, long := l, slots := i2 },
              me := i3,
              «name» := a1,
              pairs := v,
              sets := v1,
              seeds := v2,
              crews := v3,
              covers := v4,
              tag := t,
              origin := o,
              salt := a2,
              «seal» := o1
            }
            {
              terms := t1,
              parties := p,
              nodes := v5,
              steps := v6,
              publics := v7,
              lines := v8,
              regions := v9,
              ties := v10,
              numbers := v11,
              factors := v12,
              factors_ready := i4,
              own_wires := i5,
              link := o2,
              weighed := i6,
              folds := v13,
              run := b,
              checks := v14,
              covered := b1,
              rounds := v15,
              firm := o3,
              seals := o4
            } (r, s) s1 reader store1
        ok (cont (iter1, store2, reader1))
      else
        let b4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest
            r
        if b4
        then
          let r2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Region) v9 r
          let b5 ← draw.plain r2
          if b5
          then ok (cont (iter1, store1, reader))
          else
            let r3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Region) v9 r
            let b6 := core.option.Option.is_none r3.copy
            if b6
            then
              let s := alloc.vec.Vec.deref wires
              let s1 := alloc.vec.Vec.deref streams
              let (reader1, store2) ←
                draw.numbers.draw
                  {
                    terms :=
                      { n := i, f := i1, holders := a, long := l, slots := i2 },
                    me := i3,
                    «name» := a1,
                    pairs := v,
                    sets := v1,
                    seeds := v2,
                    crews := v3,
                    covers := v4,
                    tag := t,
                    origin := o,
                    salt := a2,
                    «seal» := o1
                  }
                  {
                    terms := t1,
                    parties := p,
                    nodes := v5,
                    steps := v6,
                    publics := v7,
                    lines := v8,
                    regions := v9,
                    ties := v10,
                    numbers := v11,
                    factors := v12,
                    factors_ready := i4,
                    own_wires := i5,
                    link := o2,
                    weighed := i6,
                    folds := v13,
                    run := b,
                    checks := v14,
                    covered := b1,
                    rounds := v15,
                    firm := o3,
                    seals := o4
                  } (r, s) s1 reader store1
              ok (cont (iter1, store2, reader1))
            else ok (cont (iter1, store1, reader))
        else ok (cont (iter1, store1, reader))
    else
      let b3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) rest r
      if b3
      then
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Region) v9 r
        let b4 ← draw.plain r1
        if b4
        then ok (cont (iter1, store1, reader))
        else
          let r2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Region) v9 r
          let b5 := core.option.Option.is_none r2.copy
          if b5
          then
            let s := alloc.vec.Vec.deref wires
            let s1 := alloc.vec.Vec.deref streams
            let (reader1, store2) ←
              draw.numbers.draw
                {
                  terms :=
                    { n := i, f := i1, holders := a, long := l, slots := i2 },
                  me := i3,
                  «name» := a1,
                  pairs := v,
                  sets := v1,
                  seeds := v2,
                  crews := v3,
                  covers := v4,
                  tag := t,
                  origin := o,
                  salt := a2,
                  «seal» := o1
                }
                {
                  terms := t1,
                  parties := p,
                  nodes := v5,
                  steps := v6,
                  publics := v7,
                  lines := v8,
                  regions := v9,
                  ties := v10,
                  numbers := v11,
                  factors := v12,
                  factors_ready := i4,
                  own_wires := i5,
                  link := o2,
                  weighed := i6,
                  folds := v13,
                  run := b,
                  checks := v14,
                  covered := b1,
                  rounds := v15,
                  firm := o3,
                  seals := o4
                } (r, s) s1 reader store1
            ok (cont (iter1, store2, reader1))
          else ok (cont (iter1, store1, reader))
      else ok (cont (iter1, store1, reader))

/-- [seed_engine::draw::draw_all]: loop 7:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_all_loop5
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (t1 : keys.Terms) (p : program.Parties)
  (v5 : alloc.vec.Vec program.Node) (v6 : alloc.vec.Vec program.Step)
  (v7 : alloc.vec.Vec program.Shown) (v8 : alloc.vec.Vec program.Line)
  (v9 : alloc.vec.Vec program.Region)
  (v10 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v11 : alloc.vec.Vec program.Numbers) (v12 : alloc.vec.Vec Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (o2 : Option program.Link) (i6 : Std.Usize)
  (v13 : alloc.vec.Vec program.Folds) (b : Bool)
  (v14 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o3 : Option program.firm.Firm) (o4 : Option program.sealed.Seals)
  (store1 : store.Store) (streams : alloc.vec.Vec (Array Std.U8 64#usize))
  (reader : long.Reader) (wires : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (rest : alloc.vec.Vec Bool) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2, reader1) => draw.draw_all_loop5.body i i1 a l i2 i3 a1
      v v1 v2 v3 v4 t o a2 o1 t1 p v5 v6 v7 v8 v9 v10 v11 v12 i4 i5 o2 i6 v13 b
      v14 b1 v15 o3 o4 streams wires rest iter1 store2 reader1)
    (iter, store1, reader)

/-- [seed_engine::draw::draw_all]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.draw_all
  (keys1 : keys.Keys) (plan : program.Plan) (stream : program.Use)
  (these : Slice Bool) (rid : Array Std.U8 64#usize) (store1 : store.Store) :
  Result store.Store
  := do
  let s := alloc.vec.Vec.deref keys1.seeds
  let s1 := alloc.vec.Vec.deref keys1.sets
  let streams ← long.keys s s1 stream keys1.name rid
  let reader ← long.Reader.new keys1.terms.long
  let i := Slice.len these
  let wires ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
      (alloc.vec.Vec.new Std.Usize) i
  let i1 := alloc.vec.Vec.len plan.nodes
  let wires1 ←
    draw.draw_all_loop0 { start := 0#usize, «end» := i1 } plan.nodes these
      wires
  let short ← draw.short.regions plan these
  let rest ← alloc.slice.Slice.to_vec core.clone.CloneBool these
  match short with
  | none =>
    let (store2, reader1) ←
      draw.draw_all_loop1 { start := 0#usize, «end» := keys1.terms.slots }
        keys1.terms.n keys1.terms.f keys1.terms.holders keys1.terms.long
        keys1.terms.slots keys1.me keys1.name keys1.pairs keys1.sets
        keys1.seeds keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt
        keys1.seal plan.terms plan.parties plan.nodes plan.steps plan.publics
        plan.lines plan.regions plan.ties plan.numbers plan.factors
        plan.factors_ready plan.own_wires plan.link plan.weighed plan.folds
        plan.run plan.checks plan.covered plan.rounds plan.firm plan.seals
        store1 streams reader wires1 rest
    let i2 := alloc.vec.Vec.len plan.regions
    let store3 ←
      draw.draw_all_loop2 { start := 0#usize, «end» := i2 } keys1.terms.n
        keys1.terms.f keys1.terms.holders keys1.terms.long keys1.terms.slots
        keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews
        keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal plan.terms
        plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
        plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
        plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
        plan.rounds plan.firm plan.seals store2 streams reader1 wires1 rest
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        streams
    ok store3
  | some regions =>
    let s2 := alloc.vec.Vec.deref wires1
    let s3 := alloc.vec.Vec.deref streams
    let (reader1, store2) ←
      draw.short.draw keys1 plan regions s2 s3 reader store1
    let (v, _, _) := regions
    let i2 := alloc.vec.Vec.len v
    let (wires2, rest1) ←
      draw.draw_all_loop3 { start := 0#usize, «end» := i2 } wires1 v rest
    let (store3, reader2) ←
      draw.draw_all_loop4 { start := 0#usize, «end» := keys1.terms.slots }
        keys1.terms.n keys1.terms.f keys1.terms.holders keys1.terms.long
        keys1.terms.slots keys1.me keys1.name keys1.pairs keys1.sets
        keys1.seeds keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt
        keys1.seal plan.terms plan.parties plan.nodes plan.steps plan.publics
        plan.lines plan.regions plan.ties plan.numbers plan.factors
        plan.factors_ready plan.own_wires plan.link plan.weighed plan.folds
        plan.run plan.checks plan.covered plan.rounds plan.firm plan.seals
        store2 streams reader1 wires2 rest1
    let i3 := alloc.vec.Vec.len plan.regions
    let store4 ←
      draw.draw_all_loop5 { start := 0#usize, «end» := i3 } keys1.terms.n
        keys1.terms.f keys1.terms.holders keys1.terms.long keys1.terms.slots
        keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews
        keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal plan.terms
        plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
        plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
        plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
        plan.rounds plan.firm plan.seals store3 streams reader2 wires2 rest1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        streams
    ok store4

/-- [seed_engine::draw::draw_among]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.draw_among_loop.body
  (v : alloc.vec.Vec program.Region) (stream : program.Use) (name1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (these : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done these)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v r
    let b ← program.Use.Insts.CoreCmpPartialEqUse.eq r1.stream stream
    let b1 : Bool ←
      if b
      then
        do
        let r2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Region) v r
        let (i, _) := r2.name
        ok (i = name1)
      else ok false
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        these r
    let these1 := index_mut_back b1
    ok (cont (iter1, these1))

/-- [seed_engine::draw::draw_among]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.draw_among_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (stream : program.Use) (name1 : Std.Usize) (these : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, these1) => draw.draw_among_loop.body v stream name1 iter1
      these1)
    (iter, these)

/-- [seed_engine::draw::draw_among]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.draw_among
  (keys1 : keys.Keys) (plan : program.Plan) (stream : program.Use)
  (t : (Std.Usize × Std.Usize × Std.Usize)) (rid : Array Std.U8 64#usize)
  (store1 : store.Store) :
  Result store.Store
  := do
  let (name1, «from», «to») := t
  let i := alloc.vec.Vec.len plan.regions
  let these ← alloc.vec.from_elem core.clone.CloneBool false i
  let these1 ←
    draw.draw_among_loop { start := «from», «end» := «to» } plan.regions stream
      name1 these
  let s := alloc.vec.Vec.deref these1
  draw.draw_all keys1 plan stream s rid store1

/-- [seed_engine::draw::draw]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.draw
  (keys1 : keys.Keys) (plan : program.Plan) (stream : program.Use)
  (rid : Array Std.U8 64#usize) (store1 : store.Store) :
  Result store.Store
  := do
  let i := alloc.vec.Vec.len plan.regions
  draw.draw_among keys1 plan stream (0#usize, 0#usize, i) rid store1

/-- [seed_engine::draw::{seed_engine::draw::Outside}::k]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Outside.k
  (self : draw.Outside) (w : program.Wire) : Result (Slice k.K) := do
  let d ← store.Store.point self.store w
  store.Data.k d

/-- [seed_engine::draw::{seed_engine::draw::Outside}::f]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Outside.f
  (self : draw.Outside) (w : program.Wire) : Result (Slice fq.F) := do
  let d ← store.Store.point self.store w
  store.Data.f d

/-- [seed_engine::draw::{seed_engine::draw::Outside}::p]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Outside.p
  (self : draw.Outside) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.point self.store w
  store.Data.wide d

/-- [seed_engine::draw::{seed_engine::draw::Outside}::known_k]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Outside.known_k
  (self : draw.Outside) (w : program.Wire) : Result (Slice k.K) := do
  let d ← store.Store.value self.store w
  store.Data.k d

/-- [seed_engine::draw::{seed_engine::draw::Outside}::known_f]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Outside.known_f
  (self : draw.Outside) (w : program.Wire) : Result (Slice fq.F) := do
  let d ← store.Store.value self.store w
  store.Data.f d

/-- [seed_engine::draw::{seed_engine::draw::Outside}::known_p]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.Outside.known_p
  (self : draw.Outside) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.value self.store w
  store.Data.wide d

/-- [seed_engine::draw::outside]: loop body 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop_body]
def _root_.seed_engine.draw.outside_loop.body
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec store.Data)
  (values : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × (alloc.vec.Vec store.Data)) ((alloc.vec.Vec store.Data) ×
    (alloc.vec.Vec store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, values))
  | some _ =>
    let points1 ← alloc.vec.Vec.push points store.Data.None
    let values1 ← alloc.vec.Vec.push values store.Data.None
    ok (cont (iter1, points1, values1))

/-- [seed_engine::draw::outside]: loop 0:
    Source: 'seed-engine/src/draw.rs' -/
@[rust_loop]
def _root_.seed_engine.draw.outside_loop
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec store.Data)
  (values : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, points1, values1) => draw.outside_loop.body iter1 points1
      values1)
    (iter, points, values)

/-- [seed_engine::draw::outside]:
    Source: 'seed-engine/src/draw.rs' -/
def _root_.seed_engine.draw.outside
  (keys1 : keys.Keys) (plan : program.Plan) (name1 : Array Std.U8 64#usize) :
  Result draw.Outside
  := do
  let i := alloc.vec.Vec.len plan.nodes
  let points := alloc.vec.Vec.with_capacity store.Data i
  let i1 := alloc.vec.Vec.len plan.nodes
  let values := alloc.vec.Vec.with_capacity store.Data i1
  let i2 := alloc.vec.Vec.len plan.nodes
  let (points1, values1) ←
    draw.outside_loop { start := 0#usize, «end» := i2 } points values
  let b ← program.covering.Plan.serves plan keys1
  massert b
  let store1 ←
    draw.draw keys1 plan program.Use.Release name1
      {
        points := points1,
        values := values1,
        publics := (alloc.vec.Vec.new store.Data),
        handed := (alloc.vec.Vec.new store.Data),
        stars :=
          (alloc.vec.Vec.new ((program.Wire × program.Wire) × store.Data))
      }
  ok { store := store1 }

end seed_engine
