-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineRing.Types
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::mul]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.mul_loop.body
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : poly.eight.Lanes W) (out : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W)
    × (Array W 8#usize)) (Array W 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let t ← Array.index_usize out l
    let t1 ← Array.index_usize b l
    let t2 ← WordInst.mul t t1
    let a ← Array.update out l t2
    ok (cont (iter1, b, a))

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::mul]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.mul_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : poly.eight.Lanes W) (out : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) =>
      poly.eight.Lanes.Insts.Large_enginePolyWord.mul_loop.body WordInst iter1
      b1 out1)
    (iter, b, out)

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::mul]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.mul
  {W : Type} (WordInst : poly.Word W) (self : poly.eight.Lanes W)
  (b : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  let out ←
    poly.eight.Lanes.Insts.Large_enginePolyWord.mul_loop WordInst
      { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::add]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.add_loop.body
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : poly.eight.Lanes W) (out : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W)
    × (Array W 8#usize)) (Array W 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let t ← Array.index_usize out l
    let t1 ← Array.index_usize b l
    let t2 ← WordInst.add t t1
    let a ← Array.update out l t2
    ok (cont (iter1, b, a))

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::add]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.add_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : poly.eight.Lanes W) (out : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) =>
      poly.eight.Lanes.Insts.Large_enginePolyWord.add_loop.body WordInst iter1
      b1 out1)
    (iter, b, out)

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::add]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.add
  {W : Type} (WordInst : poly.Word W) (self : poly.eight.Lanes W)
  (b : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  let out ←
    poly.eight.Lanes.Insts.Large_enginePolyWord.add_loop WordInst
      { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [large_engine::poly::eight::{impl core::default::Default for large_engine::poly::eight::Lanes<W>}::default]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Lanes.Insts.CoreDefaultDefault.default
  {W : Type} (coredefaultDefaultInst : core.default.Default W) :
  Result (poly.eight.Lanes W)
  := do
  let a ← core.default.DefaultArray.default 8#usize coredefaultDefaultInst
  ok a

/-- Trait implementation: [large_engine::poly::eight::{impl core::default::Default for large_engine::poly::eight::Lanes<W>}]
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.Lanes.Insts.CoreDefaultDefault {W : Type}
  (coredefaultDefaultInst : core.default.Default W) : core.default.Default
  (poly.eight.Lanes W) := {
  default := poly.eight.Lanes.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst
}

/-- [large_engine::poly::eight::{impl core::clone::Clone for large_engine::poly::eight::Lanes<W>}::clone]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Lanes.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W)
  (self : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [large_engine::poly::eight::{impl core::clone::Clone for large_engine::poly::eight::Lanes<W>}]
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.Lanes.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (poly.eight.Lanes W) := {
  clone := poly.eight.Lanes.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [large_engine::poly::eight::{impl core::marker::Copy for large_engine::poly::eight::Lanes<W>}]
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.Lanes.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (poly.eight.Lanes W) := {
  cloneInst := poly.eight.Lanes.Insts.CoreCloneClone
    coremarkerCopyInst.cloneInst
}

/-- Trait implementation: [large_engine::poly::eight::{impl zeroize::DefaultIsZeroes for large_engine::poly::eight::Lanes<W>}]
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes {W : Type} (WordInst :
  poly.Word W) : zeroize.DefaultIsZeroes (poly.eight.Lanes W) := {
  coremarkerCopyInst := poly.eight.Lanes.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := poly.eight.Lanes.Insts.CoreDefaultDefault
    WordInst.coredefaultDefaultInst
}

/-- [large_engine::poly::{impl large_engine::poly::Word for u32}::mul]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U32.Insts.Large_enginePolyWord.mul
  (self : Std.U32) (b : Std.U32) : Result Std.U32 := do
  ok (core.num.U32.wrapping_mul self b)

/-- [large_engine::poly::{impl large_engine::poly::Word for u32}::sub]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U32.Insts.Large_enginePolyWord.sub
  (self : Std.U32) (b : Std.U32) : Result Std.U32 := do
  ok (core.num.U32.wrapping_sub self b)

/-- [large_engine::poly::{impl large_engine::poly::Word for u32}::add]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U32.Insts.Large_enginePolyWord.add
  (self : Std.U32) (b : Std.U32) : Result Std.U32 := do
  ok (core.num.U32.wrapping_add self b)

/-- [large_engine::poly::{impl large_engine::poly::Word for u32}::wide]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U32.Insts.Large_enginePolyWord.wide (self : Std.U32) : Result Std.U64 := do
  ok (UScalar.cast .U64 self)

/-- [large_engine::poly::{impl large_engine::poly::Word for u32}::of]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U32.Insts.Large_enginePolyWord.of (x : Std.U64) : Result Std.U32 := do
  ok (UScalar.cast .U32 x)

/-- Trait implementation: [large_engine::poly::{impl large_engine::poly::Word for u32}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.U32.Insts.Large_enginePolyWord : poly.Word Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
  zeroizeDefaultIsZeroesInst := U32.Insts.ZeroizeDefaultIsZeroes
  of := U32.Insts.Large_enginePolyWord.of
  wide := U32.Insts.Large_enginePolyWord.wide
  add := U32.Insts.Large_enginePolyWord.add
  sub := U32.Insts.Large_enginePolyWord.sub
  mul := U32.Insts.Large_enginePolyWord.mul
}

/-- [large_engine::poly::eight::whole::H]
    Source: 'large-engine/src/poly/eight.rs' -/
@[global_simps, irreducible] def _root_.large_engine.poly.eight.whole.H : Std.Usize := 128#usize

/-- [large_engine::poly::eight::half::H]
    Source: 'large-engine/src/poly/eight.rs' -/
@[global_simps, irreducible] def _root_.large_engine.poly.eight.half.H : Std.Usize := 64#usize

/-- [large_engine::poly::eight::sixty_four::H]
    Source: 'large-engine/src/poly/eight.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.poly.eight.sixty_four.H : Std.Usize := 32#usize

/-- [large_engine::poly::eight::thirty_two::H]
    Source: 'large-engine/src/poly/eight.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.poly.eight.thirty_two.H : Std.Usize := 16#usize

/-- [large_engine::poly::eight::pair]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.pair_loop0.body
  {W : Type} (K : Std.Usize) (WordInst : poly.Word W)
  (a : Array (poly.eight.Lanes W) 8#usize) (b : Slice (poly.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize) (low : poly.eight.Lanes W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W))
    (poly.eight.Lanes W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some i =>
    let l ← Array.index_usize a i
    let i1 ← K - i
    let l1 ← Slice.index_usize b i1
    let l2 ← poly.eight.Lanes.Insts.Large_enginePolyWord.mul WordInst l l1
    let low1 ← poly.eight.Lanes.Insts.Large_enginePolyWord.add WordInst low l2
    ok (cont (iter1, low1))

/-- [large_engine::poly::eight::pair]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.pair_loop0
  {W : Type} (K : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (poly.eight.Lanes W) 8#usize) (b : Slice (poly.eight.Lanes W))
  (low : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  loop
    (fun (iter1, low1) => poly.eight.pair_loop0.body K WordInst a b iter1 low1)
    (iter, low)

/-- [large_engine::poly::eight::pair]: loop body 1:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.pair_loop1.body
  {W : Type} (K : Std.Usize) (WordInst : poly.Word W)
  (a : Array (poly.eight.Lanes W) 8#usize) (b : Slice (poly.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize) (high : poly.eight.Lanes W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W))
    (poly.eight.Lanes W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let l ← Array.index_usize a i
    let i1 ← 8#usize + K
    let i2 ← i1 - i
    let l1 ← Slice.index_usize b i2
    let l2 ← poly.eight.Lanes.Insts.Large_enginePolyWord.mul WordInst l l1
    let high1 ←
      poly.eight.Lanes.Insts.Large_enginePolyWord.add WordInst high l2
    ok (cont (iter1, high1))

/-- [large_engine::poly::eight::pair]: loop 1:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.pair_loop1
  {W : Type} (K : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (poly.eight.Lanes W) 8#usize) (b : Slice (poly.eight.Lanes W))
  (high : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  loop
    (fun (iter1, high1) => poly.eight.pair_loop1.body K WordInst a b iter1
      high1)
    (iter, high)

/-- [large_engine::poly::eight::pair]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.pair
  {W : Type} (K : Std.Usize) (WordInst : poly.Word W)
  (a : Array (poly.eight.Lanes W) 8#usize) (b : Slice (poly.eight.Lanes W))
  (out : Slice (poly.eight.Lanes W)) :
  Result (Slice (poly.eight.Lanes W))
  := do
  let l ← Array.index_usize a 0#usize
  let l1 ← Slice.index_usize b K
  let low ← poly.eight.Lanes.Insts.Large_enginePolyWord.mul WordInst l l1
  let high ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let i ← K + 1#usize
  let low1 ←
    poly.eight.pair_loop0 K WordInst { start := 1#usize, «end» := i } a b low
  let i1 ← K + 1#usize
  let high1 ←
    poly.eight.pair_loop1 K WordInst { start := i1, «end» := 8#usize } a b high
  let out1 ← Slice.update out K low1
  let i2 ← 8#usize + K
  Slice.update out1 i2 high1

/-- [large_engine::poly::eight::short]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.short
  {W : Type} (WordInst : poly.Word W) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (out : Slice (poly.eight.Lanes W)) :
  Result (Slice (poly.eight.Lanes W))
  := do
  let l ← Slice.index_usize a 0#usize
  let l1 ← Slice.index_usize a 1#usize
  let l2 ← Slice.index_usize a 2#usize
  let l3 ← Slice.index_usize a 3#usize
  let l4 ← Slice.index_usize a 4#usize
  let l5 ← Slice.index_usize a 5#usize
  let l6 ← Slice.index_usize a 6#usize
  let l7 ← Slice.index_usize a 7#usize
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b { «end» := 8#usize }
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out
      { «end» := 16#usize }
  let out2 ←
    poly.eight.pair 0#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out1
  let out3 ←
    poly.eight.pair 1#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out2
  let out4 ←
    poly.eight.pair 2#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out3
  let out5 ←
    poly.eight.pair 3#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out4
  let out6 ←
    poly.eight.pair 4#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out5
  let out7 ←
    poly.eight.pair 5#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out6
  let out8 ←
    poly.eight.pair 6#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out7
  let out9 ←
    poly.eight.pair 7#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out8
  ok (index_mut_back out9)

/-- [large_engine::poly::eight::base]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.base
  {W : Type} (WordInst : poly.Word W) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (out : Slice (poly.eight.Lanes W))
  (s : Slice (poly.eight.Lanes W)) :
  Result ((Slice (poly.eight.Lanes W)) × (Slice (poly.eight.Lanes W)))
  := do
  let out1 ← poly.eight.short WordInst a b out
  ok (out1, s)

/-- [large_engine::poly::eight::sixteen::H]
    Source: 'large-engine/src/poly/eight.rs' -/
@[global_simps, irreducible] def _root_.large_engine.poly.eight.sixteen.H : Std.Usize := 8#usize

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::sub]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.sub_loop.body
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : poly.eight.Lanes W) (out : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W)
    × (Array W 8#usize)) (Array W 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let t ← Array.index_usize out l
    let t1 ← Array.index_usize b l
    let t2 ← WordInst.sub t t1
    let a ← Array.update out l t2
    ok (cont (iter1, b, a))

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::sub]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.sub_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : poly.eight.Lanes W) (out : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) =>
      poly.eight.Lanes.Insts.Large_enginePolyWord.sub_loop.body WordInst iter1
      b1 out1)
    (iter, b, out)

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::sub]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.sub
  {W : Type} (WordInst : poly.Word W) (self : poly.eight.Lanes W)
  (b : poly.eight.Lanes W) :
  Result (poly.eight.Lanes W)
  := do
  let out ←
    poly.eight.Lanes.Insts.Large_enginePolyWord.sub_loop WordInst
      { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [large_engine::poly::eight::merge]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.merge_loop.body
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (middle : Slice (poly.eight.Lanes W)) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (poly.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (poly.eight.Lanes W))) (Slice (poly.eight.Lanes W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← H + i
    let l ← Slice.index_usize out i1
    let i2 ← 2#usize * H
    let i3 ← i2 + i
    let l1 ← Slice.index_usize out i3
    let both ← poly.eight.Lanes.Insts.Large_enginePolyWord.sub WordInst l l1
    let l2 ← Slice.index_usize middle i
    let l3 ← poly.eight.Lanes.Insts.Large_enginePolyWord.add WordInst both l2
    let l4 ← Slice.index_usize out i
    let l5 ← poly.eight.Lanes.Insts.Large_enginePolyWord.sub WordInst l3 l4
    let i4 ← H + i
    let out1 ← Slice.update out i4 l5
    let i5 ← H + i
    let l6 ← Slice.index_usize middle i5
    let l7 ← poly.eight.Lanes.Insts.Large_enginePolyWord.sub WordInst l6 both
    let i6 ← 3#usize * H
    let i7 ← i6 + i
    let l8 ← Slice.index_usize out1 i7
    let l9 ← poly.eight.Lanes.Insts.Large_enginePolyWord.sub WordInst l7 l8
    let i8 ← 2#usize * H
    let i9 ← i8 + i
    let s ← Slice.update out1 i9 l9
    ok (cont (iter1, s))

/-- [large_engine::poly::eight::merge]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.merge_loop
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (poly.eight.Lanes W))
  (middle : Slice (poly.eight.Lanes W)) :
  Result (Slice (poly.eight.Lanes W))
  := do
  loop
    (fun (iter1, out1) => poly.eight.merge_loop.body H WordInst middle iter1
      out1)
    (iter, out)

/-- [large_engine::poly::eight::merge]:
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.merge
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (out : Slice (poly.eight.Lanes W)) (middle : Slice (poly.eight.Lanes W)) :
  Result (Slice (poly.eight.Lanes W))
  := do
  poly.eight.merge_loop H WordInst { start := 0#usize, «end» := H } out middle

/-- [large_engine::poly::eight::halves]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.halves_loop.body
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (a : Slice (poly.eight.Lanes W)) (b : Slice (poly.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice (poly.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (poly.eight.Lanes W))) (Slice (poly.eight.Lanes W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let l ← Slice.index_usize a i
    let i1 ← H + i
    let l1 ← Slice.index_usize a i1
    let l2 ← poly.eight.Lanes.Insts.Large_enginePolyWord.add WordInst l l1
    let sums1 ← Slice.update sums i l2
    let l3 ← Slice.index_usize b i
    let i2 ← H + i
    let l4 ← Slice.index_usize b i2
    let l5 ← poly.eight.Lanes.Insts.Large_enginePolyWord.add WordInst l3 l4
    let i3 ← H + i
    let s ← Slice.update sums1 i3 l5
    ok (cont (iter1, s))

/-- [large_engine::poly::eight::halves]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.halves_loop
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (sums : Slice (poly.eight.Lanes W)) :
  Result (Slice (poly.eight.Lanes W))
  := do
  loop
    (fun (iter1, sums1) => poly.eight.halves_loop.body H WordInst a b iter1
      sums1)
    (iter, sums)

/-- [large_engine::poly::eight::halves]:
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.halves
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (a : Slice (poly.eight.Lanes W)) (b : Slice (poly.eight.Lanes W))
  (sums : Slice (poly.eight.Lanes W)) :
  Result (Slice (poly.eight.Lanes W))
  := do
  poly.eight.halves_loop H WordInst { start := 0#usize, «end» := H } a b sums

/-- [large_engine::poly::eight::sixteen]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.sixteen
  {W : Type} (WordInst : poly.Word W) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (out : Slice (poly.eight.Lanes W))
  (room : Slice (poly.eight.Lanes W)) :
  Result ((Slice (poly.eight.Lanes W)) × (Slice (poly.eight.Lanes W)))
  := do
  let i ← 2#usize * poly.eight.sixteen.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * poly.eight.sixteen.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * poly.eight.sixteen.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * poly.eight.sixteen.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * poly.eight.sixteen.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← poly.eight.halves 8#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) sums1 { «end» := poly.eight.sixteen.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      sums1 { start := poly.eight.sixteen.H }
  let (middle1, room3) ← poly.eight.base WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a1 { «end» := poly.eight.sixteen.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b1 { «end» := poly.eight.sixteen.H }
  let i5 ← 2#usize * poly.eight.sixteen.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← poly.eight.base WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) a1
      { start := poly.eight.sixteen.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) b1
      { start := poly.eight.sixteen.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * poly.eight.sixteen.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      out2 { start := i6 }
  let (s9, room5) ← poly.eight.base WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← poly.eight.merge 8#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [large_engine::poly::eight::thirty_two]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.thirty_two
  {W : Type} (WordInst : poly.Word W) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (out : Slice (poly.eight.Lanes W))
  (room : Slice (poly.eight.Lanes W)) :
  Result ((Slice (poly.eight.Lanes W)) × (Slice (poly.eight.Lanes W)))
  := do
  let i ← 2#usize * poly.eight.thirty_two.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * poly.eight.thirty_two.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * poly.eight.thirty_two.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * poly.eight.thirty_two.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * poly.eight.thirty_two.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← poly.eight.halves 16#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) sums1 { «end» := poly.eight.thirty_two.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      sums1 { start := poly.eight.thirty_two.H }
  let (middle1, room3) ← poly.eight.sixteen WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a1 { «end» := poly.eight.thirty_two.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b1 { «end» := poly.eight.thirty_two.H }
  let i5 ← 2#usize * poly.eight.thirty_two.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← poly.eight.sixteen WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) a1
      { start := poly.eight.thirty_two.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) b1
      { start := poly.eight.thirty_two.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * poly.eight.thirty_two.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      out2 { start := i6 }
  let (s9, room5) ← poly.eight.sixteen WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← poly.eight.merge 16#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [large_engine::poly::eight::sixty_four]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.sixty_four
  {W : Type} (WordInst : poly.Word W) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (out : Slice (poly.eight.Lanes W))
  (room : Slice (poly.eight.Lanes W)) :
  Result ((Slice (poly.eight.Lanes W)) × (Slice (poly.eight.Lanes W)))
  := do
  let i ← 2#usize * poly.eight.sixty_four.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * poly.eight.sixty_four.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * poly.eight.sixty_four.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * poly.eight.sixty_four.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * poly.eight.sixty_four.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← poly.eight.halves 32#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) sums1 { «end» := poly.eight.sixty_four.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      sums1 { start := poly.eight.sixty_four.H }
  let (middle1, room3) ← poly.eight.thirty_two WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a1 { «end» := poly.eight.sixty_four.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b1 { «end» := poly.eight.sixty_four.H }
  let i5 ← 2#usize * poly.eight.sixty_four.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← poly.eight.thirty_two WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) a1
      { start := poly.eight.sixty_four.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) b1
      { start := poly.eight.sixty_four.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * poly.eight.sixty_four.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      out2 { start := i6 }
  let (s9, room5) ← poly.eight.thirty_two WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← poly.eight.merge 32#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [large_engine::poly::eight::half]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.half
  {W : Type} (WordInst : poly.Word W) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (out : Slice (poly.eight.Lanes W))
  (room : Slice (poly.eight.Lanes W)) :
  Result ((Slice (poly.eight.Lanes W)) × (Slice (poly.eight.Lanes W)))
  := do
  let i ← 2#usize * poly.eight.half.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * poly.eight.half.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * poly.eight.half.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * poly.eight.half.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * poly.eight.half.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← poly.eight.halves 64#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) sums1 { «end» := poly.eight.half.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      sums1 { start := poly.eight.half.H }
  let (middle1, room3) ← poly.eight.sixty_four WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a1 { «end» := poly.eight.half.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b1 { «end» := poly.eight.half.H }
  let i5 ← 2#usize * poly.eight.half.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← poly.eight.sixty_four WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) a1
      { start := poly.eight.half.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) b1
      { start := poly.eight.half.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * poly.eight.half.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      out2 { start := i6 }
  let (s9, room5) ← poly.eight.sixty_four WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← poly.eight.merge 64#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [large_engine::poly::eight::whole]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.whole
  {W : Type} (WordInst : poly.Word W) (a : Slice (poly.eight.Lanes W))
  (b : Slice (poly.eight.Lanes W)) (out : Slice (poly.eight.Lanes W))
  (room : Slice (poly.eight.Lanes W)) :
  Result ((Slice (poly.eight.Lanes W)) × (Slice (poly.eight.Lanes W)))
  := do
  let i ← 2#usize * poly.eight.whole.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * poly.eight.whole.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * poly.eight.whole.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * poly.eight.whole.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * poly.eight.whole.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← poly.eight.halves 128#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) sums1 { «end» := poly.eight.whole.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      sums1 { start := poly.eight.whole.H }
  let (middle1, room3) ← poly.eight.half WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) a1 { «end» := poly.eight.whole.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) b1 { «end» := poly.eight.whole.H }
  let i5 ← 2#usize * poly.eight.whole.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (poly.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← poly.eight.half WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) a1
      { start := poly.eight.whole.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W)) b1
      { start := poly.eight.whole.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * poly.eight.whole.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (poly.eight.Lanes W))
      out2 { start := i6 }
  let (s9, room5) ← poly.eight.half WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← poly.eight.merge 128#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [large_engine::poly::eight::{large_engine::poly::eight::Room<W>}::add]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.Room.add_loop.body
  {W : Type} (WordInst : poly.Word W) (out : Slice (poly.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes W) 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (poly.eight.Lanes W) 512#usize)) (Array (poly.eight.Lanes W) 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let l ← Array.index_usize «to» i
    let l1 ← Slice.index_usize out i
    let l2 ← poly.eight.Lanes.Insts.Large_enginePolyWord.add WordInst l l1
    let a ← Array.update «to» i l2
    ok (cont (iter1, a))

/-- [large_engine::poly::eight::{large_engine::poly::eight::Room<W>}::add]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.Room.add_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes W) 512#usize)
  (out : Slice (poly.eight.Lanes W)) :
  Result (Array (poly.eight.Lanes W) 512#usize)
  := do
  loop
    (fun (iter1, to1) => poly.eight.Room.add_loop.body WordInst out iter1 to1)
    (iter, «to»)

/-- [large_engine::poly::eight::{large_engine::poly::eight::Room<W>}::add]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Room.add
  {W : Type} (WordInst : poly.Word W) (self : poly.eight.Room W)
  («to» : Array (poly.eight.Lanes W) 512#usize)
  (a : Array (poly.eight.Lanes W) 256#usize)
  (b : Array (poly.eight.Lanes W) 256#usize) :
  Result ((poly.eight.Room W) × (Array (poly.eight.Lanes W) 512#usize))
  := do
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice b)
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.out)
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.room)
  let (s4, s5) ← poly.eight.whole WordInst s s1 s2 s3
  let v := deref_mut_back s4
  let out ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (poly.eight.Lanes W)) v { «end» := 512#usize }
  let v1 := deref_mut_back1 s5
  let to1 ←
    poly.eight.Room.add_loop WordInst { start := 0#usize, «end» := 512#usize }
      «to» out
  ok ({ out := v, room := v1 }, to1)

/-- [large_engine::poly::zero]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.zero
  {W : Type} (WordInst : poly.Word W) : Result (Array W 256#usize) := do
  let t ← WordInst.coredefaultDefaultInst.default
  ok (Array.repeat 256#usize t)

/-- [large_engine::poly::reduce]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.reduce_loop0.body
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (high : Array W 276#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 276#usize))
    (Array W 276#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let i1 ← 264#usize + i
    let t ← Array.index_usize high i1
    let i2 ← 261#usize + i
    let t1 ← Array.index_usize high i2
    let t2 ← WordInst.add t t1
    let i3 ← 256#usize + i
    let t3 ← Array.index_usize high i3
    let «over» ← WordInst.add t2 t3
    let i4 ← 10#usize + i
    let t4 ← Array.index_usize high i4
    let t5 ← WordInst.sub t4 «over»
    let i5 ← 10#usize + i
    let a ← Array.update high i5 t5
    ok (cont (iter1, a))

/-- [large_engine::poly::reduce]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.reduce_loop0
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (high : Array W 276#usize) :
  Result (Array W 276#usize)
  := do
  loop
    (fun (iter1, high1) => poly.reduce_loop0.body WordInst iter1 high1)
    (iter, high)

/-- [large_engine::poly::reduce]: loop body 1:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.reduce_loop1.body
  {W : Type} (WordInst : poly.Word W) (wide : Array W 512#usize)
  (high : Array W 276#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Array.index_usize wide i
    let i1 ← 10#usize + i
    let t1 ← Array.index_usize high i1
    let i2 ← 8#usize + i
    let t2 ← Array.index_usize high i2
    let t3 ← WordInst.add t1 t2
    let i3 ← 5#usize + i
    let t4 ← Array.index_usize high i3
    let t5 ← WordInst.add t3 t4
    let t6 ← Array.index_usize high i
    let t7 ← WordInst.add t5 t6
    let t8 ← WordInst.sub t t7
    let a ← Array.update out i t8
    ok (cont (iter1, a))

/-- [large_engine::poly::reduce]: loop 1:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.reduce_loop1
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (wide : Array W 512#usize) (high : Array W 276#usize)
  (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => poly.reduce_loop1.body WordInst wide high iter1 out1)
    (iter, out)

/-- [large_engine::poly::reduce]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.reduce
  {W : Type} (WordInst : poly.Word W) (wide : Array W 512#usize) :
  Result (Array W 256#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let high := Array.repeat 276#usize t
  let out ← poly.zero WordInst
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice W)) high
      { start := 10#usize, «end» := 266#usize }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice W)) wide
      { start := 256#usize }
  let s2 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst s s1
  let high1 := index_mut_back s2
  let high2 ←
    poly.reduce_loop0 WordInst { start := 0#usize, «end» := 10#usize } high1
  let out1 ←
    poly.reduce_loop1 WordInst { start := 0#usize, «end» := 256#usize } wide
      high2 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      WordInst.zeroizeDefaultIsZeroesInst) high2
  ok out1

/-- [large_engine::poly::eight::across]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.across_loop.body
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (x : poly.eight.Lanes W) (out : W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.eight.Lanes W)
    × W) W)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let t ← Array.index_usize x l
    let out1 ← WordInst.add out t
    ok (cont (iter1, x, out1))

/-- [large_engine::poly::eight::across]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.across_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (x : poly.eight.Lanes W) (out : W) :
  Result W
  := do
  loop
    (fun (iter1, x1, out1) => poly.eight.across_loop.body WordInst iter1 x1
      out1)
    (iter, x, out)

/-- [large_engine::poly::eight::across]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.across
  {W : Type} (WordInst : poly.Word W) (x : poly.eight.Lanes W) : Result W := do
  let out ← WordInst.coredefaultDefaultInst.default
  poly.eight.across_loop WordInst { start := 0#usize, «end» := 8#usize } x out

/-- [large_engine::poly::eight::total]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.total_loop.body
  {W : Type} (WordInst : poly.Word W)
  («from» : Array (poly.eight.Lanes W) 512#usize)
  (iter : core.ops.range.Range Std.Usize) (wide : Array W 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 512#usize))
    (Array W 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let l ← Array.index_usize «from» i
    let t ← poly.eight.across WordInst l
    let a ← Array.update wide i t
    ok (cont (iter1, a))

/-- [large_engine::poly::eight::total]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.total_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  («from» : Array (poly.eight.Lanes W) 512#usize) (wide : Array W 512#usize) :
  Result (Array W 512#usize)
  := do
  loop
    (fun (iter1, wide1) => poly.eight.total_loop.body WordInst «from» iter1
      wide1)
    (iter, wide)

/-- [large_engine::poly::eight::total]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.total
  {W : Type} (WordInst : poly.Word W)
  («from» : Array (poly.eight.Lanes W) 512#usize) :
  Result (Array W 256#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let wide := Array.repeat 512#usize t
  let wide1 ←
    poly.eight.total_loop WordInst { start := 0#usize, «end» := 512#usize }
      «from» wide
  poly.reduce WordInst wide1

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::wide]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.wide
  {W : Type} (WordInst : poly.Word W) (self : poly.eight.Lanes W) :
  Result Std.U64
  := do
  let t ← Array.index_usize self 0#usize
  WordInst.wide t

/-- [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}::of]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord.of
  {W : Type} (WordInst : poly.Word W) (x : Std.U64) :
  Result (poly.eight.Lanes W)
  := do
  let t ← WordInst.of x
  let a := Array.repeat 8#usize t
  ok a

/-- Trait implementation: [large_engine::poly::eight::{impl large_engine::poly::Word for large_engine::poly::eight::Lanes<W>}]
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.Lanes.Insts.Large_enginePolyWord {W : Type} (WordInst :
  poly.Word W) : poly.Word (poly.eight.Lanes W) := {
  coremarkerCopyInst := poly.eight.Lanes.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := poly.eight.Lanes.Insts.CoreDefaultDefault
    WordInst.coredefaultDefaultInst
  zeroizeDefaultIsZeroesInst := poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    WordInst
  of := poly.eight.Lanes.Insts.Large_enginePolyWord.of WordInst
  wide := poly.eight.Lanes.Insts.Large_enginePolyWord.wide WordInst
  add := poly.eight.Lanes.Insts.Large_enginePolyWord.add WordInst
  sub := poly.eight.Lanes.Insts.Large_enginePolyWord.sub WordInst
  mul := poly.eight.Lanes.Insts.Large_enginePolyWord.mul WordInst
}

/-- [large_engine::poly::eight::put]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.put_loop.body
  {W : Type} (lane : Std.Usize) (a : Array W 256#usize)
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
    let i1 ← lane % 8#usize
    let (l, index_mut_back) ← Array.index_mut_usize «to» i
    let a1 ← Array.update l i1 t
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [large_engine::poly::eight::put]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.put_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  («to» : Array (poly.eight.Lanes W) 256#usize) (lane : Std.Usize)
  (a : Array W 256#usize) :
  Result (Array (poly.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, to1) => poly.eight.put_loop.body lane a iter1 to1)
    (iter, «to»)

/-- [large_engine::poly::eight::put]:
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.put
  {W : Type} (WordInst : poly.Word W)
  («to» : Array (poly.eight.Lanes W) 256#usize) (lane : Std.Usize)
  (a : Array W 256#usize) :
  Result (Array (poly.eight.Lanes W) 256#usize)
  := do
  poly.eight.put_loop { start := 0#usize, «end» := 256#usize } «to» lane a

/-- [large_engine::poly::eight::take]: loop body 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.eight.take_loop.body
  {W : Type} («from» : Array (poly.eight.Lanes W) 256#usize) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lane % 8#usize
    let l ← Array.index_usize «from» i
    let t ← Array.index_usize l i1
    let a ← Array.update out i t
    ok (cont (iter1, a))

/-- [large_engine::poly::eight::take]: loop 0:
    Source: 'large-engine/src/poly/eight.rs' -/
@[rust_loop]
def _root_.large_engine.poly.eight.take_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  («from» : Array (poly.eight.Lanes W) 256#usize) (lane : Std.Usize)
  (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => poly.eight.take_loop.body «from» lane iter1 out1)
    (iter, out)

/-- [large_engine::poly::eight::take]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.take
  {W : Type} (WordInst : poly.Word W)
  («from» : Array (poly.eight.Lanes W) 256#usize) (lane : Std.Usize) :
  Result (Array W 256#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let out := Array.repeat 256#usize t
  poly.eight.take_loop { start := 0#usize, «end» := 256#usize } «from» lane out

/-- [large_engine::poly::join_run]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.join_run_loop.body
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W) (x : Slice W)
  (iter : core.ops.range.Range Std.Usize) (y : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← H + i
    let t ← Slice.index_usize y i1
    let i2 ← 4#usize * H
    let i3 ← i2 + i
    let t1 ← Slice.index_usize x i3
    let t2 ← Slice.index_usize x i
    let t3 ← WordInst.sub t1 t2
    let i4 ← 2#usize * H
    let i5 ← i4 + i
    let t4 ← Slice.index_usize x i5
    let t5 ← WordInst.sub t3 t4
    let t6 ← WordInst.add t t5
    let i6 ← H + i
    let s ← Slice.update y i6 t6
    ok (cont (iter1, s))

/-- [large_engine::poly::join_run]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.join_run_loop
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (x : Slice W) (y : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, y1) => poly.join_run_loop.body H WordInst x iter1 y1)
    (iter, y)

/-- [large_engine::poly::join_run]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.join_run
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W) (x : Slice W)
  (y : Slice W) :
  Result (Slice W)
  := do
  let i ← 4#usize * H
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) x { «end» := i }
  let y1 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst y s
  let i1 ← 2#usize * H
  poly.join_run_loop H WordInst { start := 0#usize, «end» := i1 } x y1

/-- [large_engine::poly::join]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.join_loop.body
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W) («from» : Slice W)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some r =>
    let i ← 6#usize * H
    let i1 ← i * r
    let i2 ← 6#usize * H
    let i3 ← r + 1#usize
    let i4 ← i2 * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        W) «from» { start := i1, «end» := i4 }
    let i5 ← 4#usize * H
    let i6 ← i5 * r
    let i7 ← 4#usize * H
    let i8 ← r + 1#usize
    let i9 ← i7 * i8
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice W) «to»
        { start := i6, «end» := i9 }
    let s2 ← poly.join_run H WordInst s s1
    let to1 := index_mut_back s2
    ok (cont (iter1, to1))

/-- [large_engine::poly::join]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.join_loop
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) («from» : Slice W) («to» : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, to1) => poly.join_loop.body H WordInst «from» iter1 to1)
    (iter, «to»)

/-- [large_engine::poly::join]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.join
  {W : Type} (H : Std.Usize) (WordInst : poly.Word W) («from» : Slice W)
  («to» : Slice W) :
  Result (Slice W)
  := do
  let i := Slice.len «from»
  let i1 ← 6#usize * H
  let i2 ← i / i1
  poly.join_loop H WordInst { start := 0#usize, «end» := i2 } «from» «to»

/-- [large_engine::poly::{large_engine::poly::Sum<W>}::wide]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Sum.wide
  {W : Type} (WordInst : poly.Word W) (self : poly.Sum W) :
  Result (Array W 512#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let two := Array.repeat 1152#usize t
  let t1 ← WordInst.coredefaultDefaultInst.default
  let one := Array.repeat 768#usize t1
  let t2 ← WordInst.coredefaultDefaultInst.default
  let out := Array.repeat 512#usize t2
  let s ← lift (Array.to_slice self)
  let s1 ← core.slice.SliceArray.as_flattened s
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut two)
  let s3 ← poly.join 32#usize WordInst s1 s2
  let two1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice two1)
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut one)
  let s6 ← poly.join 64#usize WordInst s4 s5
  let one1 := to_slice_mut_back1 s6
  let s7 ← lift (Array.to_slice one1)
  let (s8, to_slice_mut_back2) ← lift (Array.to_slice_mut out)
  let s9 ← poly.join 128#usize WordInst s7 s8
  ok (to_slice_mut_back2 s9)

/-- [large_engine::poly::{large_engine::poly::Sum<W>}::reduce]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Sum.reduce
  {W : Type} (WordInst : poly.Word W) (self : poly.Sum W) :
  Result (Array W 256#usize)
  := do
  let a ← poly.Sum.wide WordInst self
  poly.reduce WordInst a

/-- [large_engine::poly::add_times]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.add_times_loop.body
  {W : Type} {N : Std.Usize} (WordInst : poly.Word W) (x : W) (y : Slice W)
  (iter : core.ops.range.Range Std.Usize) (run1 : Array W N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W N)) (Array W
    N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some i =>
    let t ← Array.index_usize run1 i
    let t1 ← Slice.index_usize y i
    let t2 ← WordInst.mul x t1
    let t3 ← WordInst.add t t2
    let a ← Array.update run1 i t3
    ok (cont (iter1, a))

/-- [large_engine::poly::add_times]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.add_times_loop
  {W : Type} {N : Std.Usize} (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (run1 : Array W N) (x : W)
  (y : Slice W) :
  Result (Array W N)
  := do
  loop
    (fun (iter1, run2) => poly.add_times_loop.body WordInst x y iter1 run2)
    (iter, run1)

/-- [large_engine::poly::add_times]:
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.add_times
  {W : Type} {N : Std.Usize} (WordInst : poly.Word W) (run1 : Array W N)
  (x : W) (y : Slice W) :
  Result (Array W N)
  := do
  poly.add_times_loop WordInst { start := 0#usize, «end» := N } run1 x y

/-- [large_engine::poly::add_eight]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.add_eight_loop.body
  {W : Type} (WordInst : poly.Word W) (a : Slice W) (b : Slice W)
  (q : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (run1 : Array W 40#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 40#usize))
    (Array W 40#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some step =>
    let i ← core.hint.black_box step
    let i1 ← i % 8#usize
    let i2 ← 8#usize * q
    let i3 ← i2 + i1
    let t ← Slice.index_usize a i3
    let i4 ← 8#usize - i1
    let i5 ← 48#usize - i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        W) b { start := i4, «end» := i5 }
    let run2 ← poly.add_times WordInst run1 t s
    ok (cont (iter1, run2))

/-- [large_engine::poly::add_eight]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.add_eight_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (run1 : Array W 40#usize) (a : Slice W) (b : Slice W) (q : Std.Usize) :
  Result (Array W 40#usize)
  := do
  loop
    (fun (iter1, run2) => poly.add_eight_loop.body WordInst a b q iter1 run2)
    (iter, run1)

/-- [large_engine::poly::add_eight]:
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.add_eight
  {W : Type} (WordInst : poly.Word W) (run1 : Array W 40#usize) (a : Slice W)
  (b : Slice W) (q : Std.Usize) :
  Result (Array W 40#usize)
  := do
  poly.add_eight_loop WordInst { start := 0#usize, «end» := 8#usize } run1 a b
    q

/-- [large_engine::poly::add_short]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.add_short_loop.body
  {W : Type} (WordInst : poly.Word W) (a : Slice W) (b : Slice W)
  (iter : core.ops.range.Range Std.Usize) (sum : Array W 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 64#usize))
    (Array W 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some q =>
    let t ← WordInst.coredefaultDefaultInst.default
    let run1 := Array.repeat 40#usize t
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut run1)
    let i ← 8#usize * q
    let i1 ← 8#usize * q
    let i2 ← i1 + 40#usize
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice W)) sum
        { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst s s1
    let run2 := to_slice_mut_back s2
    let run3 ← poly.add_eight WordInst run2 a b q
    let i3 ← 8#usize * q
    let i4 ← 8#usize * q
    let i5 ← i4 + 40#usize
    let (s3, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice W)) sum
        { start := i3, «end» := i5 }
    let s4 ← lift (Array.to_slice run3)
    let s5 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst s3 s4
    let sum1 := index_mut_back s5
    ok (cont (iter1, sum1))

/-- [large_engine::poly::add_short]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.add_short_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (sum : Array W 64#usize) (a : Slice W) (b : Slice W) :
  Result (Array W 64#usize)
  := do
  loop
    (fun (iter1, sum1) => poly.add_short_loop.body WordInst a b iter1 sum1)
    (iter, sum)

/-- [large_engine::poly::add_short]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.add_short
  {W : Type} (WordInst : poly.Word W) (sum : Array W 64#usize) (a : Slice W)
  (b : Slice W) :
  Result (Array W 64#usize)
  := do
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) a { «end» := 32#usize }
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) b { «end» := 48#usize }
  poly.add_short_loop WordInst { start := 0#usize, «end» := 4#usize } sum a1 b1

/-- [large_engine::poly::{large_engine::poly::Sum<W>}::add]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.Sum.add_loop.body
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : poly.Sum W) (a : poly.Spread W) (b : poly.Spread W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (poly.Sum W) ×
    (poly.Spread W) × (poly.Spread W)) (poly.Sum W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some t =>
    let (a1, index_mut_back) ← Array.index_mut_usize self t
    let i ← 40#usize * t
    let i1 ← i + 8#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice W)) a { start := i1 }
    let i2 ← 40#usize * t
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice W)) b { start := i2 }
    let a2 ← poly.add_short WordInst a1 s s1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3, a, b))

/-- [large_engine::poly::{large_engine::poly::Sum<W>}::add]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.Sum.add_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : poly.Sum W) (a : poly.Spread W) (b : poly.Spread W) :
  Result (poly.Sum W)
  := do
  loop
    (fun (iter1, self1, a1, b1) => poly.Sum.add_loop.body WordInst iter1 self1
      a1 b1)
    (iter, self, a, b)

/-- [large_engine::poly::{large_engine::poly::Sum<W>}::add]:
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Sum.add
  {W : Type} (WordInst : poly.Word W) (self : poly.Sum W) (a : poly.Spread W)
  (b : poly.Spread W) :
  Result (poly.Sum W)
  := do
  poly.Sum.add_loop WordInst { start := 0#usize, «end» := 27#usize } self a b

/-- [large_engine::poly::{impl core::default::Default for large_engine::poly::Sum<W>}::default]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Sum.Insts.CoreDefaultDefault.default
  {W : Type} (WordInst : poly.Word W) : Result (poly.Sum W) := do
  let t ← WordInst.coredefaultDefaultInst.default
  let a := Array.repeat 64#usize t
  let a1 := Array.repeat 27#usize a
  ok a1

/-- [large_engine::poly::cut_run]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.cut_run_loop.body
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : poly.Word W)
  (x : Slice W) (iter : core.ops.range.Range Std.Usize) (y : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let t ← Slice.index_usize x i
    let i1 ← H + i
    let t1 ← Slice.index_usize x i1
    let t2 ← WordInst.add t t1
    let i2 ← 2#usize * STEP
    let i3 ← i2 + i
    let s ← Slice.update y i3 t2
    ok (cont (iter1, s))

/-- [large_engine::poly::cut_run]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.cut_run_loop
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) (x : Slice W) (y : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, y1) => poly.cut_run_loop.body H STEP WordInst x iter1 y1)
    (iter, y)

/-- [large_engine::poly::cut_run]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.cut_run
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : poly.Word W)
  (x : Slice W) (y : Slice W) :
  Result (Slice W)
  := do
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice W) y { «end» := H }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) x { «end» := H }
  let s2 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst s s1
  let y1 := index_mut_back s2
  let i ← STEP + H
  let (s3, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice W) y1
      { start := STEP, «end» := i }
  let s4 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice W) x { start := H }
  let s5 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst s3 s4
  let y2 := index_mut_back1 s5
  poly.cut_run_loop H STEP WordInst { start := 0#usize, «end» := H } x y2

/-- [large_engine::poly::cut]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.cut_loop.body
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : poly.Word W)
  («from» : Slice W) (iter : core.ops.range.Range Std.Usize) («to» : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some r =>
    let i ← 2#usize * H
    let i1 ← i * r
    let i2 ← 2#usize * H
    let i3 ← r + 1#usize
    let i4 ← i2 * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        W) «from» { start := i1, «end» := i4 }
    let i5 ← 3#usize * STEP
    let i6 ← i5 * r
    let i7 ← 3#usize * STEP
    let i8 ← r + 1#usize
    let i9 ← i7 * i8
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice W) «to»
        { start := i6, «end» := i9 }
    let s2 ← poly.cut_run H STEP WordInst s s1
    let to1 := index_mut_back s2
    ok (cont (iter1, to1))

/-- [large_engine::poly::cut]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.cut_loop
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : poly.Word W)
  (iter : core.ops.range.Range Std.Usize) («from» : Slice W) («to» : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, to1) => poly.cut_loop.body H STEP WordInst «from» iter1 to1)
    (iter, «to»)

/-- [large_engine::poly::cut]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.cut
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : poly.Word W)
  («from» : Slice W) («to» : Slice W) :
  Result (Slice W)
  := do
  let i := Slice.len «from»
  let i1 ← 2#usize * H
  let i2 ← i / i1
  poly.cut_loop H STEP WordInst { start := 0#usize, «end» := i2 } «from» «to»

/-- [large_engine::poly::{large_engine::poly::Spread<W>}::set]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Spread.set
  {W : Type} (WordInst : poly.Word W) (self : poly.Spread W)
  (a : Array W 256#usize) :
  Result (poly.Spread W)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let one := Array.repeat 384#usize t
  let t1 ← WordInst.coredefaultDefaultInst.default
  let two := Array.repeat 576#usize t1
  let s ← lift (Array.to_slice a)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut one)
  let s2 ← poly.cut 128#usize 128#usize WordInst s s1
  let one1 := to_slice_mut_back s2
  let s3 ← lift (Array.to_slice one1)
  let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut two)
  let s5 ← poly.cut 64#usize 64#usize WordInst s3 s4
  let two1 := to_slice_mut_back1 s5
  let s6 ← lift (Array.to_slice two1)
  let (s7, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice W)) self
      { start := 8#usize }
  let s8 ← poly.cut 32#usize 40#usize WordInst s6 s7
  let a1 := index_mut_back s8
  ok a1

/-- [large_engine::poly::{impl core::default::Default for large_engine::poly::Spread<W>}::default]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Spread.Insts.CoreDefaultDefault.default
  {W : Type} (WordInst : poly.Word W) : Result (poly.Spread W) := do
  let t ← WordInst.coredefaultDefaultInst.default
  let a := Array.repeat 1088#usize t
  ok a

/-- [large_engine::poly::{large_engine::poly::Spread<W>}::of]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Spread.of
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize) :
  Result (poly.Spread W)
  := do
  let out ← poly.Spread.Insts.CoreDefaultDefault.default WordInst
  poly.Spread.set WordInst out a

/-- [large_engine::poly::times]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.times
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize)
  (b : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  let sum ← poly.Sum.Insts.CoreDefaultDefault.default WordInst
  let s ← poly.Spread.of WordInst a
  let s1 ← poly.Spread.of WordInst b
  let sum1 ← poly.Sum.add WordInst sum s s1
  poly.Sum.reduce WordInst sum1

/-- [large_engine::poly::plus]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.plus_loop.body
  {W : Type} (WordInst : poly.Word W) (b : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Array.index_usize out i
    let t1 ← Array.index_usize b i
    let t2 ← WordInst.add t t1
    let a ← Array.update out i t2
    ok (cont (iter1, a))

/-- [large_engine::poly::plus]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.plus_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : Array W 256#usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => poly.plus_loop.body WordInst b iter1 out1)
    (iter, out)

/-- [large_engine::poly::plus]:
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.plus
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize)
  (b : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  poly.plus_loop WordInst { start := 0#usize, «end» := 256#usize } b a

/-- [large_engine::poly::modulus]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.modulus_loop.body
  {W : Type} (WordInst : poly.Word W) (i : Std.Usize) (i1 : Std.U8)
  (z : Array W 256#usize) (iter : core.ops.range.Range Std.Usize)
  (value : Array W 256#usize) (slope : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize) ×
    (Array W 256#usize)) ((Array W 256#usize) × (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (value, slope))
  | some i2 =>
    let a ← poly.times WordInst slope z
    let slope1 ← poly.plus WordInst a value
    let value1 ← poly.times WordInst value z
    let t ← Array.index_usize value1 0#usize
    let i3 ← lift (UScalar.cast .U64 i1)
    let i4 ← i - 1#usize
    let i5 ← i4 - i2
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 1#u64)
    let t1 ← WordInst.of i7
    let t2 ← WordInst.add t t1
    let a1 ← Array.update value1 0#usize t2
    ok (cont (iter1, a1, slope1))

/-- [large_engine::poly::modulus]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.modulus_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.U8) (z : Array W 256#usize)
  (value : Array W 256#usize) (slope : Array W 256#usize) :
  Result ((Array W 256#usize) × (Array W 256#usize))
  := do
  loop
    (fun (iter1, value1, slope1) => poly.modulus_loop.body WordInst i i1 z
      iter1 value1 slope1)
    (iter, value, slope)

/-- [large_engine::poly::modulus]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.modulus
  {W : Type} (WordInst : poly.Word W) (e : seed_engine.small.Small)
  (z : Array W 256#usize) :
  Result ((Array W 256#usize) × (Array W 256#usize))
  := do
  let slope ← poly.zero WordInst
  let t ← Array.index_usize z 0#usize
  let i ← lift (UScalar.cast .U64 e.low)
  let i1 ← e.m - 1#usize
  let i2 ← i >>> i1
  let i3 ← lift (i2 &&& 1#u64)
  let t1 ← WordInst.of i3
  let t2 ← WordInst.add t t1
  let a ← Array.update z 0#usize t2
  let t3 ← WordInst.of 1#u64
  let a1 ← Array.update slope 0#usize t3
  poly.modulus_loop WordInst { start := 1#usize, «end» := e.m } e.m e.low z a
    a1

/-- [large_engine::poly::minus]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.minus_loop.body
  {W : Type} (WordInst : poly.Word W) (b : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Array.index_usize out i
    let t1 ← Array.index_usize b i
    let t2 ← WordInst.sub t t1
    let a ← Array.update out i t2
    ok (cont (iter1, a))

/-- [large_engine::poly::minus]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.minus_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : Array W 256#usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => poly.minus_loop.body WordInst b iter1 out1)
    (iter, out)

/-- [large_engine::poly::minus]:
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.minus
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize)
  (b : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  poly.minus_loop WordInst { start := 0#usize, «end» := 256#usize } b a

/-- [large_engine::poly::sharpen]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.sharpen
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize)
  (h : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  let a1 ← poly.zero WordInst
  let a2 ← poly.times WordInst a h
  let rest ← poly.minus WordInst a1 a2
  let t ← Array.index_usize rest 0#usize
  let t1 ← WordInst.of 2#u64
  let t2 ← WordInst.add t t1
  let rest1 ← Array.update rest 0#usize t2
  poly.times WordInst h rest1

/-- [large_engine::poly::steps]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.steps (n : Std.Usize) : Result Std.Usize := do
  let i ← core.num.Usize.next_power_of_two n
  let i1 ← core.num.Usize.trailing_zeros i
  ok (UScalar.cast .Usize i1)

/-- [large_engine::poly::low]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.low_loop.body
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Array.index_usize a i
    let i1 ← WordInst.wide t
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← i % 64#usize
    let i4 ← i2 <<< i3
    let i5 ← i / 64#usize
    let i6 ← Array.index_usize out i5
    let i7 ← lift (i6 ||| i4)
    let a1 ← Array.update out i5 i7
    ok (cont (iter1, a1))

/-- [large_engine::poly::low]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.low_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => poly.low_loop.body WordInst a iter1 out1)
    (iter, out)

/-- [large_engine::poly::low]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.low
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize) :
  Result seed_engine.k.K
  := do
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    poly.low_loop WordInst { start := 0#usize, «end» := 256#usize } a out
  ok out1

/-- [large_engine::poly::lift]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.lift_loop.body
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : seed_engine.k.K) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K ×
    (Array W 256#usize)) (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 64#usize
    let i2 ← Array.index_usize a i1
    let i3 ← i % 64#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u64)
    let t ← WordInst.of i5
    let a1 ← Array.update out i t
    ok (cont (iter1, a, a1))

/-- [large_engine::poly::lift]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.lift_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : seed_engine.k.K) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, a1, out1) => poly.lift_loop.body WordInst iter1 a1 out1)
    (iter, a, out)

/-- [large_engine::poly::lift]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.lift
  {W : Type} (WordInst : poly.Word W) (a : seed_engine.k.K) :
  Result (Array W 256#usize)
  := do
  let out ← poly.zero WordInst
  poly.lift_loop WordInst { start := 0#usize, «end» := 256#usize } a out

/-- [large_engine::poly::powers]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.powers_loop0.body
  {W : Type} (WordInst : poly.Word W) (e : seed_engine.small.Small)
  (iter : core.ops.range.Range Std.Usize) (z : Array W 256#usize)
  (h : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize) ×
    (Array W 256#usize)) (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some _ =>
    let (value, slope) ← poly.modulus WordInst e z
    let h1 ← poly.sharpen WordInst slope h
    let a ← poly.times WordInst value h1
    let z1 ← poly.minus WordInst z a
    ok (cont (iter1, z1, h1))

/-- [large_engine::poly::powers]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.powers_loop0
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (e : seed_engine.small.Small) (z : Array W 256#usize) (h : Array W 256#usize)
  :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, z1, h1) => poly.powers_loop0.body WordInst e iter1 z1 h1)
    (iter, z, h)

/-- [large_engine::poly::powers]: loop body 1:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.powers_loop1.body
  {W : Type} (WordInst : poly.Word W) (z : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out i
    let a1 ← poly.times WordInst a z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out c
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [large_engine::poly::powers]: loop 1:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.powers_loop1
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (z : Array W 256#usize) (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => poly.powers_loop1.body WordInst z iter1 out1)
    (iter, out)

/-- [large_engine::poly::powers]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.powers
  {W : Type} (WordInst : poly.Word W) (e : seed_engine.small.Small)
  (n : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let a ← seed_engine.k.K.powers e
  let k ← Array.index_usize a 1#usize
  let z ← poly.lift WordInst k
  let (_, a1) ← poly.modulus WordInst e z
  let k1 ← poly.low WordInst a1
  let k2 ← seed_engine.k.K.inverse k1
  let h ← poly.lift WordInst k2
  let i ← poly.steps n
  let z1 ← poly.powers_loop0 WordInst { start := 0#usize, «end» := i } e z h
  let a2 ← poly.zero WordInst
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      WordInst.coremarkerCopyInst.cloneInst) a2 e.m
  let t ← WordInst.of 1#u64
  let (a3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
      256#usize)) out 0#usize
  let a4 ← Array.update a3 0#usize t
  let v := index_mut_back a4
  poly.powers_loop1 WordInst { start := 1#usize, «end» := e.m } z1 v

/-- [large_engine::poly::inverse]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.inverse_loop.body
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ => let out1 ← poly.sharpen WordInst a out
              ok (cont (iter1, out1))

/-- [large_engine::poly::inverse]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.inverse_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => poly.inverse_loop.body WordInst a iter1 out1)
    (iter, out)

/-- [large_engine::poly::inverse]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.inverse
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize) (n : Std.Usize) :
  Result (Array W 256#usize)
  := do
  let k ← poly.low WordInst a
  let k1 ← seed_engine.k.K.inverse k
  let out ← poly.lift WordInst k1
  let i ← poly.steps n
  poly.inverse_loop WordInst { start := 0#usize, «end» := i } a out

/-- [large_engine::poly::add_scaled]: loop body 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop_body]
def _root_.large_engine.poly.add_scaled_loop.body
  {W : Type} (WordInst : poly.Word W) (a : Array W 256#usize) (s : W)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let t ← Slice.index_usize «to» i
    let t1 ← Array.index_usize a i
    let t2 ← WordInst.mul t1 s
    let t3 ← WordInst.add t t2
    let s1 ← Slice.update «to» i t3
    ok (cont (iter1, s1))

/-- [large_engine::poly::add_scaled]: loop 0:
    Source: 'large-engine/src/poly.rs' -/
@[rust_loop]
def _root_.large_engine.poly.add_scaled_loop
  {W : Type} (WordInst : poly.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (s : W) («to» : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, to1) => poly.add_scaled_loop.body WordInst a s iter1 to1)
    (iter, «to»)

/-- [large_engine::poly::add_scaled]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.add_scaled
  {W : Type} (WordInst : poly.Word W) («to» : Slice W) (a : Array W 256#usize)
  (s : W) :
  Result (Slice W)
  := do
  let (to1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice W) «to»
      { «end» := 256#usize }
  let to2 ←
    poly.add_scaled_loop WordInst { start := 0#usize, «end» := 256#usize } a s
      to1
  ok (index_mut_back to2)

/-- [large_engine::poly::eight::{large_engine::poly::eight::Room<W>}::new]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Room.new
  {W : Type} (WordInst : poly.Word W) : Result (poly.eight.Room W) := do
  let l ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let v ←
    alloc.vec.from_elem (poly.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst) l 512#usize
  let l1 ←
    poly.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let v1 ←
    alloc.vec.from_elem (poly.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst) l1 1024#usize
  ok { out := v, room := v1 }

/-- [large_engine::poly::eight::{impl core::ops::drop::Drop for large_engine::poly::eight::Room<W>}::drop]:
    Source: 'large-engine/src/poly/eight.rs' -/
def _root_.large_engine.poly.eight.Room.Insts.CoreOpsDropDrop.drop
  {W : Type} (WordInst : poly.Word W) (self : poly.eight.Room W) :
  Result (poly.eight.Room W)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes WordInst)) self.out
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes WordInst)) self.room
  ok { out := v, room := v1 }

/-- [large_engine::poly::{impl large_engine::poly::Word for u64}::mul]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U64.Insts.Large_enginePolyWord.mul
  (self : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_mul self b)

/-- [large_engine::poly::{impl large_engine::poly::Word for u64}::sub]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U64.Insts.Large_enginePolyWord.sub
  (self : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_sub self b)

/-- [large_engine::poly::{impl large_engine::poly::Word for u64}::add]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U64.Insts.Large_enginePolyWord.add
  (self : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_add self b)

/-- [large_engine::poly::{impl large_engine::poly::Word for u64}::wide]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U64.Insts.Large_enginePolyWord.wide (self : Std.U64) : Result Std.U64 := do
  ok self

/-- [large_engine::poly::{impl large_engine::poly::Word for u64}::of]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.U64.Insts.Large_enginePolyWord.of (x : Std.U64) : Result Std.U64 := do
  ok x

/-- Trait implementation: [large_engine::poly::{impl large_engine::poly::Word for u64}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.U64.Insts.Large_enginePolyWord : poly.Word Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
  zeroizeDefaultIsZeroesInst := U64.Insts.ZeroizeDefaultIsZeroes
  of := U64.Insts.Large_enginePolyWord.of
  wide := U64.Insts.Large_enginePolyWord.wide
  add := U64.Insts.Large_enginePolyWord.add
  sub := U64.Insts.Large_enginePolyWord.sub
  mul := U64.Insts.Large_enginePolyWord.mul
}

/-- [large_engine::poly::MINIMAL]
    Source: 'large-engine/src/poly.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.poly.MINIMAL : Array (Array Std.U64 8#usize) 32#usize :=
  Array.make 32#usize [
    Array.make 8#usize [
      5195247251424712054#u64, 10944535558283080841#u64,
      10637215071404175684#u64, 185753172182236865#u64,
      4977823912323746011#u64, 11091280476290071222#u64,
      13028854356779550195#u64, 3878528338597005643#u64
      ],
    Array.make 8#usize [
      1649619286970196905#u64, 9034661200825224067#u64,
      11094685548194844136#u64, 17847034268873610598#u64,
      15089106827574879438#u64, 10607159584892503659#u64,
      3727254622855436000#u64, 4301713596880434618#u64
      ],
    Array.make 8#usize [
      6491859339394745694#u64, 2733503478979985054#u64,
      13467925719495848112#u64, 7830374444454247478#u64,
      9678785587794873441#u64, 3470786311632876866#u64, 600601818296840492#u64,
      1227369242236111698#u64
      ],
    Array.make 8#usize [
      6387040959394801655#u64, 11531199073571215086#u64,
      3342610962055127271#u64, 8784622170412272234#u64,
      5308194040705526640#u64, 11112899356187400427#u64,
      10668570813396121935#u64, 1523965638418595476#u64
      ],
    Array.make 8#usize [
      9460124125786621633#u64, 3053816063513628134#u64,
      7372830436012380067#u64, 1258308070375876397#u64,
      2505271495111048522#u64, 13484306697165179303#u64, 84005864237204255#u64,
      262122509407820684#u64
      ],
    Array.make 8#usize [
      18151549621275354255#u64, 14889371830936618116#u64,
      3743413757216144919#u64, 14837289423064371414#u64,
      6552223659192300357#u64, 10098952874836094498#u64,
      17256829307596687715#u64, 14687998314230983252#u64
      ],
    Array.make 8#usize [
      12272856258859695592#u64, 11757419034238483662#u64,
      13227204254885675059#u64, 10319616224362015615#u64,
      9849347804538727163#u64, 14592821862754812051#u64,
      2199140429114747799#u64, 9414835129857472885#u64
      ],
    Array.make 8#usize [
      17334684854733760392#u64, 11327468665262162195#u64,
      18441134344211837322#u64, 3507649172070050479#u64,
      6838557509668428433#u64, 3260090376863670885#u64,
      4213643571564587027#u64, 10979785701414197164#u64
      ],
    Array.make 8#usize [
      3888805328057666403#u64, 15666186970538987301#u64,
      5617532636919296658#u64, 16047592332748268370#u64,
      9939543387548561904#u64, 8012989179666088938#u64, 896874194358289753#u64,
      15912222800689919771#u64
      ],
    Array.make 8#usize [
      14138997789358801115#u64, 14968483433811142826#u64,
      17983000475895874289#u64, 18336001650064190268#u64,
      17922245266194695198#u64, 9656291312009340066#u64,
      6096737669150561250#u64, 12794085641145240582#u64
      ],
    Array.make 8#usize [
      13388609441902332206#u64, 473782787076324688#u64,
      2360544233038064898#u64, 17442143957047834168#u64,
      11976350532529819251#u64, 10483603438211819731#u64,
      9800904616318026042#u64, 4381632407706993127#u64
      ],
    Array.make 8#usize [
      2950653908583397103#u64, 11211347020302159953#u64,
      16372518472270614807#u64, 8881086458126421079#u64,
      1404768683996536012#u64, 4124800538011894297#u64,
      5997982260036374018#u64, 7256457407021851828#u64
      ],
    Array.make 8#usize [
      8059630674577314172#u64, 534073657350768317#u64,
      10465621585864606197#u64, 11269115258565684897#u64,
      12225027047956274208#u64, 11024991035687847464#u64,
      11352138233062922075#u64, 11128995738376689851#u64
      ],
    Array.make 8#usize [
      5658674147266338980#u64, 9969045167096308472#u64,
      16608768239861759689#u64, 10406999682221052948#u64,
      3005397257938025820#u64, 18305444026664377745#u64,
      17108543393405666065#u64, 5500739448071548021#u64
      ],
    Array.make 8#usize [
      10836922045243549500#u64, 8104653538330758563#u64,
      12272227513594428256#u64, 12276465359321170049#u64,
      15285077885301793471#u64, 15246144522299693701#u64,
      13455274750524869860#u64, 8642450535994446669#u64
      ],
    Array.make 8#usize [
      9166980965960796732#u64, 11428911067190420475#u64,
      275575516374435111#u64, 6106100629656602923#u64, 8852638295727536600#u64,
      6892503131132399516#u64, 7053229535350756103#u64, 3782337757105140851#u64
      ],
    Array.make 8#usize [
      14099764407671637055#u64, 4825341296244426994#u64,
      6008839084527230320#u64, 9847765648501330830#u64,
      3662458900066866848#u64, 17266206677552655570#u64,
      16584567813621942821#u64, 7702903931265454484#u64
      ],
    Array.make 8#usize [
      15191486446831441408#u64, 16095824180462675864#u64,
      6546340895100606484#u64, 5184342977680938130#u64,
      7662608230283129040#u64, 17106658693146644373#u64,
      10496591319161793730#u64, 16618452861071211332#u64
      ],
    Array.make 8#usize [
      15213739558772160756#u64, 1980751510342832772#u64,
      4505547253635348928#u64, 11512004081366948961#u64,
      5963692945339581865#u64, 16729949110224983503#u64,
      818017899868648939#u64, 13537915037413583033#u64
      ],
    Array.make 8#usize [
      3541055249325987055#u64, 4312814440701697232#u64,
      13274471512265906412#u64, 82056301842047080#u64, 9244985070037652836#u64,
      521601386269502209#u64, 17978496953306666156#u64, 1859612236011549821#u64
      ],
    Array.make 8#usize [
      7142752851176016605#u64, 18233500789663767177#u64,
      16326325446621088571#u64, 4949809749325370504#u64,
      8191120674292099311#u64, 10797549502703505337#u64,
      7867551433642631946#u64, 12545414244742018837#u64
      ],
    Array.make 8#usize [
      2696199335770514106#u64, 2836066290683766130#u64,
      14130008608524017798#u64, 7985397007525307331#u64,
      10618959607464405287#u64, 5904050420612234906#u64,
      5268502063388996274#u64, 17198381109621729095#u64
      ],
    Array.make 8#usize [
      8131403086748674282#u64, 11155606197627381037#u64,
      8239977307926792066#u64, 10857876509173615947#u64,
      7998775085202105224#u64, 9330382963518444926#u64,
      18113174495512929477#u64, 1827180465387676118#u64
      ],
    Array.make 8#usize [
      15874074653658959627#u64, 12163158613964144267#u64,
      10845794494177114209#u64, 8050591911452551228#u64,
      1054411270007959959#u64, 12182556261051746626#u64,
      16536835771823055966#u64, 10608032088335415816#u64
      ],
    Array.make 8#usize [
      7764280292693841635#u64, 122386282147390966#u64,
      15005304215265124152#u64, 8515489328729678353#u64,
      18293878467815622775#u64, 11549650131110944094#u64,
      13863392571196122653#u64, 2704908095559639894#u64
      ],
    Array.make 8#usize [
      5020832495886702985#u64, 7319065729174612499#u64, 695782008058750221#u64,
      11809194283930732373#u64, 10442818304223019240#u64,
      1115298676741907357#u64, 1520862174515908779#u64, 5166522429398507247#u64
      ],
    Array.make 8#usize [
      13420725154563298622#u64, 13531892707125338750#u64,
      7500350324563037993#u64, 10602348340129825419#u64,
      13213433170937919991#u64, 16546099261815488065#u64,
      11965867787682231743#u64, 4518256552818785010#u64
      ],
    Array.make 8#usize [
      17017219409746878041#u64, 1348845216810054817#u64,
      7087622725461893320#u64, 15528625176878879193#u64,
      454267829208836508#u64, 4699546148183161765#u64, 4292802208127188312#u64,
      15458307900584707432#u64
      ],
    Array.make 8#usize [
      4749294646225266865#u64, 2328901753161405800#u64, 468309858411400758#u64,
      11650959150384769773#u64, 5657251885506378755#u64,
      15856836164897919910#u64, 2967578736474902377#u64,
      3895574473356047593#u64
      ],
    Array.make 8#usize [
      13903467532945402744#u64, 14982289205781273344#u64,
      11282884025716134805#u64, 18023266602696954234#u64,
      2280045298214284442#u64, 17098576019781200368#u64,
      511583269697608069#u64, 6453108821945166145#u64
      ],
    Array.make 8#usize [
      15817107349186111280#u64, 9322225174019121904#u64,
      15441225917791040650#u64, 10562812040104611402#u64,
      3333473304633544942#u64, 1116284046842833407#u64,
      12557137693093039111#u64, 15892705201673617554#u64
      ],
    Array.make 8#usize [
      8373759799286164231#u64, 1262168871061094979#u64,
      13913714957450475402#u64, 2107195224291279164#u64,
      12415510379399841663#u64, 18338218355693113100#u64,
      5007922675803252688#u64, 13093948823087192320#u64
      ]
    ]

/-- Trait implementation: [large_engine::poly::eight::{impl core::ops::drop::Drop for large_engine::poly::eight::Room<W>}]
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.Room.Insts.CoreOpsDropDrop {W : Type} (WordInst : poly.Word W) :
  core.ops.drop.Drop (poly.eight.Room W) := {
  drop := poly.eight.Room.Insts.CoreOpsDropDrop.drop WordInst
}

/-- [large_engine::poly::{impl core::clone::Clone for large_engine::poly::Spread<W>}::clone]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Spread.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : poly.Spread W) :
  Result (poly.Spread W)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [large_engine::poly::{impl core::clone::Clone for large_engine::poly::Spread<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Spread.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (poly.Spread W) := {
  clone := poly.Spread.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [large_engine::poly::{impl core::marker::Copy for large_engine::poly::Spread<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Spread.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (poly.Spread W) := {
  cloneInst := poly.Spread.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- Trait implementation: [large_engine::poly::{impl core::default::Default for large_engine::poly::Spread<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Spread.Insts.CoreDefaultDefault {W : Type} (WordInst : poly.Word W) :
  core.default.Default (poly.Spread W) := {
  default := poly.Spread.Insts.CoreDefaultDefault.default WordInst
}

/-- Trait implementation: [large_engine::poly::{impl zeroize::DefaultIsZeroes for large_engine::poly::Spread<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Spread.Insts.ZeroizeDefaultIsZeroes {W : Type} (WordInst : poly.Word
  W) : zeroize.DefaultIsZeroes (poly.Spread W) := {
  coremarkerCopyInst := poly.Spread.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := poly.Spread.Insts.CoreDefaultDefault WordInst
}

/-- [large_engine::poly::{impl core::clone::Clone for large_engine::poly::Sum<W>}::clone]:
    Source: 'large-engine/src/poly.rs' -/
def _root_.large_engine.poly.Sum.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : poly.Sum W) :
  Result (poly.Sum W)
  := do
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 64#usize
      corecloneCloneInst) self
  ok a

/-- Trait implementation: [large_engine::poly::{impl core::clone::Clone for large_engine::poly::Sum<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Sum.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (poly.Sum W) := {
  clone := poly.Sum.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [large_engine::poly::{impl core::marker::Copy for large_engine::poly::Sum<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Sum.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (poly.Sum W) := {
  cloneInst := poly.Sum.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- Trait implementation: [large_engine::poly::{impl core::default::Default for large_engine::poly::Sum<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Sum.Insts.CoreDefaultDefault {W : Type} (WordInst : poly.Word W) :
  core.default.Default (poly.Sum W) := {
  default := poly.Sum.Insts.CoreDefaultDefault.default WordInst
}

/-- Trait implementation: [large_engine::poly::{impl zeroize::DefaultIsZeroes for large_engine::poly::Sum<W>}]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Sum.Insts.ZeroizeDefaultIsZeroes {W : Type} (WordInst : poly.Word W) :
  zeroize.DefaultIsZeroes (poly.Sum W) := {
  coremarkerCopyInst := poly.Sum.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := poly.Sum.Insts.CoreDefaultDefault WordInst
}

end large_engine
