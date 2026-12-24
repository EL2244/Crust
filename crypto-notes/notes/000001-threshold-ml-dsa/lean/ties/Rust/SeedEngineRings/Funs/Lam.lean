-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRings.Types
import Rust.SeedEngineRings.Funs.LamRoots
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::lam::eight::{impl core::clone::Clone for seed_engine::lam::eight::Lanes<W>}::clone]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Lanes.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W)
  (self : lam.eight.Lanes W) :
  Result (lam.eight.Lanes W)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [seed_engine::lam::eight::{impl core::clone::Clone for seed_engine::lam::eight::Lanes<W>}]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.Lanes.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (lam.eight.Lanes W) := {
  clone := lam.eight.Lanes.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [seed_engine::lam::eight::{impl core::marker::Copy for seed_engine::lam::eight::Lanes<W>}]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.Lanes.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (lam.eight.Lanes W) := {
  cloneInst := lam.eight.Lanes.Insts.CoreCloneClone
    coremarkerCopyInst.cloneInst
}

/-- [seed_engine::lam::eight::{impl core::default::Default for seed_engine::lam::eight::Lanes<W>}::default]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Lanes.Insts.CoreDefaultDefault.default
  {W : Type} (coredefaultDefaultInst : core.default.Default W) :
  Result (lam.eight.Lanes W)
  := do
  let a ← core.default.DefaultArray.default 8#usize coredefaultDefaultInst
  ok a

/-- Trait implementation: [seed_engine::lam::eight::{impl core::default::Default for seed_engine::lam::eight::Lanes<W>}]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.Lanes.Insts.CoreDefaultDefault {W : Type} (coredefaultDefaultInst
  : core.default.Default W) : core.default.Default (lam.eight.Lanes W) := {
  default := lam.eight.Lanes.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst
}

/-- Trait implementation: [seed_engine::lam::eight::{impl zeroize::DefaultIsZeroes for seed_engine::lam::eight::Lanes<W>}]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes {W : Type} (WordInst :
  lam.Word W) : zeroize.DefaultIsZeroes (lam.eight.Lanes W) := {
  coremarkerCopyInst := lam.eight.Lanes.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := lam.eight.Lanes.Insts.CoreDefaultDefault
    WordInst.coredefaultDefaultInst
}

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::mul]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.mul_loop.body
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : lam.eight.Lanes W) (out : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Lanes W) ×
    (Array W 8#usize)) (Array W 8#usize))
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

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::mul]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.mul_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : lam.eight.Lanes W) (out : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) =>
      lam.eight.Lanes.Insts.Seed_engineLamWord.mul_loop.body WordInst iter1 b1
      out1)
    (iter, b, out)

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::mul]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.mul
  {W : Type} (WordInst : lam.Word W) (self : lam.eight.Lanes W)
  (b : lam.eight.Lanes W) :
  Result (lam.eight.Lanes W)
  := do
  let out ←
    lam.eight.Lanes.Insts.Seed_engineLamWord.mul_loop WordInst
      { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::sub]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.sub_loop.body
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : lam.eight.Lanes W) (out : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Lanes W) ×
    (Array W 8#usize)) (Array W 8#usize))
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

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::sub]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.sub_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : lam.eight.Lanes W) (out : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) =>
      lam.eight.Lanes.Insts.Seed_engineLamWord.sub_loop.body WordInst iter1 b1
      out1)
    (iter, b, out)

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::sub]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.sub
  {W : Type} (WordInst : lam.Word W) (self : lam.eight.Lanes W)
  (b : lam.eight.Lanes W) :
  Result (lam.eight.Lanes W)
  := do
  let out ←
    lam.eight.Lanes.Insts.Seed_engineLamWord.sub_loop WordInst
      { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::add]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.add_loop.body
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : lam.eight.Lanes W) (out : Array W 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Lanes W) ×
    (Array W 8#usize)) (Array W 8#usize))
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

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::add]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.add_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : lam.eight.Lanes W) (out : Array W 8#usize) :
  Result (Array W 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) =>
      lam.eight.Lanes.Insts.Seed_engineLamWord.add_loop.body WordInst iter1 b1
      out1)
    (iter, b, out)

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::add]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.add
  {W : Type} (WordInst : lam.Word W) (self : lam.eight.Lanes W)
  (b : lam.eight.Lanes W) :
  Result (lam.eight.Lanes W)
  := do
  let out ←
    lam.eight.Lanes.Insts.Seed_engineLamWord.add_loop WordInst
      { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::wide]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.wide
  {W : Type} (WordInst : lam.Word W) (self : lam.eight.Lanes W) :
  Result Std.U64
  := do
  let t ← Array.index_usize self 0#usize
  WordInst.wide t

/-- [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}::of]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.of
  {W : Type} (WordInst : lam.Word W) (x : Std.U64) :
  Result (lam.eight.Lanes W)
  := do
  let t ← WordInst.of x
  let a := Array.repeat 8#usize t
  ok a

/-- Trait implementation: [seed_engine::lam::eight::{impl seed_engine::lam::Word for seed_engine::lam::eight::Lanes<W>}]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord {W : Type} (WordInst : lam.Word W)
  : lam.Word (lam.eight.Lanes W) := {
  coremarkerCopyInst := lam.eight.Lanes.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := lam.eight.Lanes.Insts.CoreDefaultDefault
    WordInst.coredefaultDefaultInst
  zeroizeDefaultIsZeroesInst := lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
    WordInst
  of := lam.eight.Lanes.Insts.Seed_engineLamWord.of WordInst
  wide := lam.eight.Lanes.Insts.Seed_engineLamWord.wide WordInst
  add := lam.eight.Lanes.Insts.Seed_engineLamWord.add WordInst
  sub := lam.eight.Lanes.Insts.Seed_engineLamWord.sub WordInst
  mul := lam.eight.Lanes.Insts.Seed_engineLamWord.mul WordInst
}

/-- [seed_engine::lam::eight::put]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.put_loop.body
  {W : Type} (lane : Std.Usize) (a : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (lam.eight.Lanes W) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 256#usize)) (Array (lam.eight.Lanes W) 256#usize))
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

/-- [seed_engine::lam::eight::put]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.put_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  («to» : Array (lam.eight.Lanes W) 256#usize) (lane : Std.Usize)
  (a : Array W 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, to1) => lam.eight.put_loop.body lane a iter1 to1)
    (iter, «to»)

/-- [seed_engine::lam::eight::put]:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.put
  {W : Type} (WordInst : lam.Word W)
  («to» : Array (lam.eight.Lanes W) 256#usize) (lane : Std.Usize)
  (a : Array W 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  lam.eight.put_loop { start := 0#usize, «end» := 256#usize } «to» lane a

/-- [seed_engine::lam::eight::take]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.take_loop.body
  {W : Type} («from» : Array (lam.eight.Lanes W) 256#usize) (lane : Std.Usize)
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

/-- [seed_engine::lam::eight::take]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.take_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  («from» : Array (lam.eight.Lanes W) 256#usize) (lane : Std.Usize)
  (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.eight.take_loop.body «from» lane iter1 out1)
    (iter, out)

/-- [seed_engine::lam::eight::take]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.take
  {W : Type} (WordInst : lam.Word W)
  («from» : Array (lam.eight.Lanes W) 256#usize) (lane : Std.Usize) :
  Result (Array W 256#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let out := Array.repeat 256#usize t
  lam.eight.take_loop { start := 0#usize, «end» := 256#usize } «from» lane out

/-- [seed_engine::lam::eight::spread]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.spread_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (lam.eight.Lanes W) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 256#usize)) (Array (lam.eight.Lanes W) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Array.index_usize a i
    let a1 := Array.repeat 8#usize t
    let a2 ← Array.update out i a1
    ok (cont (iter1, a2))

/-- [seed_engine::lam::eight::spread]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.spread_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (out : Array (lam.eight.Lanes W) 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.eight.spread_loop.body WordInst a iter1 out1)
    (iter, out)

/-- [seed_engine::lam::eight::spread]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.spread
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let out := Array.repeat 256#usize l
  lam.eight.spread_loop WordInst { start := 0#usize, «end» := 256#usize } a out

/-- [seed_engine::lam::eight::across]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.across_loop.body
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (x : lam.eight.Lanes W) (out : W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Lanes W) ×
    W) W)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let t ← Array.index_usize x l
    let out1 ← WordInst.add out t
    ok (cont (iter1, x, out1))

/-- [seed_engine::lam::eight::across]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.across_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (x : lam.eight.Lanes W) (out : W) :
  Result W
  := do
  loop
    (fun (iter1, x1, out1) => lam.eight.across_loop.body WordInst iter1 x1
      out1)
    (iter, x, out)

/-- [seed_engine::lam::eight::across]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.across
  {W : Type} (WordInst : lam.Word W) (x : lam.eight.Lanes W) : Result W := do
  let out ← WordInst.coredefaultDefaultInst.default
  lam.eight.across_loop WordInst { start := 0#usize, «end» := 8#usize } x out

/-- [seed_engine::lam::zero]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.zero
  {W : Type} (WordInst : lam.Word W) : Result (Array W 256#usize) := do
  let t ← WordInst.coredefaultDefaultInst.default
  ok (Array.repeat 256#usize t)

/-- [seed_engine::lam::reduce]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.reduce_loop0.body
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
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

/-- [seed_engine::lam::reduce]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.reduce_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (high : Array W 276#usize) :
  Result (Array W 276#usize)
  := do
  loop
    (fun (iter1, high1) => lam.reduce_loop0.body WordInst iter1 high1)
    (iter, high)

/-- [seed_engine::lam::reduce]: loop body 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.reduce_loop1.body
  {W : Type} (WordInst : lam.Word W) (wide : Array W 512#usize)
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

/-- [seed_engine::lam::reduce]: loop 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.reduce_loop1
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (wide : Array W 512#usize) (high : Array W 276#usize)
  (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.reduce_loop1.body WordInst wide high iter1 out1)
    (iter, out)

/-- [seed_engine::lam::reduce]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.reduce
  {W : Type} (WordInst : lam.Word W) (wide : Array W 512#usize) :
  Result (Array W 256#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let high := Array.repeat 276#usize t
  let out ← lam.zero WordInst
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
    lam.reduce_loop0 WordInst { start := 0#usize, «end» := 10#usize } high1
  let out1 ←
    lam.reduce_loop1 WordInst { start := 0#usize, «end» := 256#usize } wide
      high2 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      WordInst.zeroizeDefaultIsZeroesInst) high2
  ok out1

/-- [seed_engine::lam::eight::total]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.total_loop.body
  {W : Type} (WordInst : lam.Word W)
  («from» : Array (lam.eight.Lanes W) 512#usize)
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
    let t ← lam.eight.across WordInst l
    let a ← Array.update wide i t
    ok (cont (iter1, a))

/-- [seed_engine::lam::eight::total]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.total_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («from» : Array (lam.eight.Lanes W) 512#usize) (wide : Array W 512#usize) :
  Result (Array W 512#usize)
  := do
  loop
    (fun (iter1, wide1) => lam.eight.total_loop.body WordInst «from» iter1
      wide1)
    (iter, wide)

/-- [seed_engine::lam::eight::total]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.total
  {W : Type} (WordInst : lam.Word W)
  («from» : Array (lam.eight.Lanes W) 512#usize) :
  Result (Array W 256#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let wide := Array.repeat 512#usize t
  let wide1 ←
    lam.eight.total_loop WordInst { start := 0#usize, «end» := 512#usize }
      «from» wide
  lam.reduce WordInst wide1

/-- [seed_engine::lam::eight::pair]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.pair_loop0.body
  {W : Type} (K : Std.Usize) (WordInst : lam.Word W)
  (a : Array (lam.eight.Lanes W) 8#usize) (b : Slice (lam.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize) (low : lam.eight.Lanes W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Lanes W))
    (lam.eight.Lanes W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some i =>
    let l ← Array.index_usize a i
    let i1 ← K - i
    let l1 ← Slice.index_usize b i1
    let l2 ← lam.eight.Lanes.Insts.Seed_engineLamWord.mul WordInst l l1
    let low1 ← lam.eight.Lanes.Insts.Seed_engineLamWord.add WordInst low l2
    ok (cont (iter1, low1))

/-- [seed_engine::lam::eight::pair]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.pair_loop0
  {W : Type} (K : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (lam.eight.Lanes W) 8#usize) (b : Slice (lam.eight.Lanes W))
  (low : lam.eight.Lanes W) :
  Result (lam.eight.Lanes W)
  := do
  loop
    (fun (iter1, low1) => lam.eight.pair_loop0.body K WordInst a b iter1 low1)
    (iter, low)

/-- [seed_engine::lam::eight::pair]: loop body 1:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.pair_loop1.body
  {W : Type} (K : Std.Usize) (WordInst : lam.Word W)
  (a : Array (lam.eight.Lanes W) 8#usize) (b : Slice (lam.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize) (high : lam.eight.Lanes W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Lanes W))
    (lam.eight.Lanes W))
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
    let l2 ← lam.eight.Lanes.Insts.Seed_engineLamWord.mul WordInst l l1
    let high1 ← lam.eight.Lanes.Insts.Seed_engineLamWord.add WordInst high l2
    ok (cont (iter1, high1))

/-- [seed_engine::lam::eight::pair]: loop 1:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.pair_loop1
  {W : Type} (K : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (lam.eight.Lanes W) 8#usize) (b : Slice (lam.eight.Lanes W))
  (high : lam.eight.Lanes W) :
  Result (lam.eight.Lanes W)
  := do
  loop
    (fun (iter1, high1) => lam.eight.pair_loop1.body K WordInst a b iter1
      high1)
    (iter, high)

/-- [seed_engine::lam::eight::pair]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.pair
  {W : Type} (K : Std.Usize) (WordInst : lam.Word W)
  (a : Array (lam.eight.Lanes W) 8#usize) (b : Slice (lam.eight.Lanes W))
  (out : Slice (lam.eight.Lanes W)) :
  Result (Slice (lam.eight.Lanes W))
  := do
  let l ← Array.index_usize a 0#usize
  let l1 ← Slice.index_usize b K
  let low ← lam.eight.Lanes.Insts.Seed_engineLamWord.mul WordInst l l1
  let high ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let i ← K + 1#usize
  let low1 ←
    lam.eight.pair_loop0 K WordInst { start := 1#usize, «end» := i } a b low
  let i1 ← K + 1#usize
  let high1 ←
    lam.eight.pair_loop1 K WordInst { start := i1, «end» := 8#usize } a b high
  let out1 ← Slice.update out K low1
  let i2 ← 8#usize + K
  Slice.update out1 i2 high1

/-- [seed_engine::lam::eight::short]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.short
  {W : Type} (WordInst : lam.Word W) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (out : Slice (lam.eight.Lanes W)) :
  Result (Slice (lam.eight.Lanes W))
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
      (lam.eight.Lanes W)) b { «end» := 8#usize }
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out
      { «end» := 16#usize }
  let out2 ←
    lam.eight.pair 0#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out1
  let out3 ←
    lam.eight.pair 1#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out2
  let out4 ←
    lam.eight.pair 2#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out3
  let out5 ←
    lam.eight.pair 3#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out4
  let out6 ←
    lam.eight.pair 4#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out5
  let out7 ←
    lam.eight.pair 5#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out6
  let out8 ←
    lam.eight.pair 6#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out7
  let out9 ←
    lam.eight.pair 7#usize WordInst
      (Array.make 8#usize [ l, l1, l2, l3, l4, l5, l6, l7 ]) b1 out8
  ok (index_mut_back out9)

/-- [seed_engine::lam::eight::halves]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.halves_loop.body
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (a : Slice (lam.eight.Lanes W)) (b : Slice (lam.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice (lam.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (lam.eight.Lanes W))) (Slice (lam.eight.Lanes W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let l ← Slice.index_usize a i
    let i1 ← H + i
    let l1 ← Slice.index_usize a i1
    let l2 ← lam.eight.Lanes.Insts.Seed_engineLamWord.add WordInst l l1
    let sums1 ← Slice.update sums i l2
    let l3 ← Slice.index_usize b i
    let i2 ← H + i
    let l4 ← Slice.index_usize b i2
    let l5 ← lam.eight.Lanes.Insts.Seed_engineLamWord.add WordInst l3 l4
    let i3 ← H + i
    let s ← Slice.update sums1 i3 l5
    ok (cont (iter1, s))

/-- [seed_engine::lam::eight::halves]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.halves_loop
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (sums : Slice (lam.eight.Lanes W)) :
  Result (Slice (lam.eight.Lanes W))
  := do
  loop
    (fun (iter1, sums1) => lam.eight.halves_loop.body H WordInst a b iter1
      sums1)
    (iter, sums)

/-- [seed_engine::lam::eight::halves]:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.halves
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (a : Slice (lam.eight.Lanes W)) (b : Slice (lam.eight.Lanes W))
  (sums : Slice (lam.eight.Lanes W)) :
  Result (Slice (lam.eight.Lanes W))
  := do
  lam.eight.halves_loop H WordInst { start := 0#usize, «end» := H } a b sums

/-- [seed_engine::lam::eight::merge]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.merge_loop.body
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (middle : Slice (lam.eight.Lanes W)) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (lam.eight.Lanes W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (lam.eight.Lanes W))) (Slice (lam.eight.Lanes W)))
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
    let both ← lam.eight.Lanes.Insts.Seed_engineLamWord.sub WordInst l l1
    let l2 ← Slice.index_usize middle i
    let l3 ← lam.eight.Lanes.Insts.Seed_engineLamWord.add WordInst both l2
    let l4 ← Slice.index_usize out i
    let l5 ← lam.eight.Lanes.Insts.Seed_engineLamWord.sub WordInst l3 l4
    let i4 ← H + i
    let out1 ← Slice.update out i4 l5
    let i5 ← H + i
    let l6 ← Slice.index_usize middle i5
    let l7 ← lam.eight.Lanes.Insts.Seed_engineLamWord.sub WordInst l6 both
    let i6 ← 3#usize * H
    let i7 ← i6 + i
    let l8 ← Slice.index_usize out1 i7
    let l9 ← lam.eight.Lanes.Insts.Seed_engineLamWord.sub WordInst l7 l8
    let i8 ← 2#usize * H
    let i9 ← i8 + i
    let s ← Slice.update out1 i9 l9
    ok (cont (iter1, s))

/-- [seed_engine::lam::eight::merge]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.merge_loop
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (lam.eight.Lanes W))
  (middle : Slice (lam.eight.Lanes W)) :
  Result (Slice (lam.eight.Lanes W))
  := do
  loop
    (fun (iter1, out1) => lam.eight.merge_loop.body H WordInst middle iter1
      out1)
    (iter, out)

/-- [seed_engine::lam::eight::merge]:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.merge
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (out : Slice (lam.eight.Lanes W)) (middle : Slice (lam.eight.Lanes W)) :
  Result (Slice (lam.eight.Lanes W))
  := do
  lam.eight.merge_loop H WordInst { start := 0#usize, «end» := H } out middle

/-- [seed_engine::lam::eight::base]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.base
  {W : Type} (WordInst : lam.Word W) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (out : Slice (lam.eight.Lanes W))
  (s : Slice (lam.eight.Lanes W)) :
  Result ((Slice (lam.eight.Lanes W)) × (Slice (lam.eight.Lanes W)))
  := do
  let out1 ← lam.eight.short WordInst a b out
  ok (out1, s)

/-- [seed_engine::lam::eight::sixteen::H]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.lam.eight.sixteen.H : Std.Usize := 8#usize

/-- [seed_engine::lam::eight::sixteen]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.sixteen
  {W : Type} (WordInst : lam.Word W) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (out : Slice (lam.eight.Lanes W))
  (room : Slice (lam.eight.Lanes W)) :
  Result ((Slice (lam.eight.Lanes W)) × (Slice (lam.eight.Lanes W)))
  := do
  let i ← 2#usize * lam.eight.sixteen.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * lam.eight.sixteen.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * lam.eight.sixteen.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * lam.eight.sixteen.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * lam.eight.sixteen.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← lam.eight.halves 8#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) sums1 { «end» := lam.eight.sixteen.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W))
      sums1 { start := lam.eight.sixteen.H }
  let (middle1, room3) ← lam.eight.base WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a1 { «end» := lam.eight.sixteen.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b1 { «end» := lam.eight.sixteen.H }
  let i5 ← 2#usize * lam.eight.sixteen.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← lam.eight.base WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) a1
      { start := lam.eight.sixteen.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) b1
      { start := lam.eight.sixteen.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * lam.eight.sixteen.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) out2
      { start := i6 }
  let (s9, room5) ← lam.eight.base WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← lam.eight.merge 8#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [seed_engine::lam::eight::thirty_two::H]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.lam.eight.thirty_two.H : Std.Usize := 16#usize

/-- [seed_engine::lam::eight::thirty_two]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.thirty_two
  {W : Type} (WordInst : lam.Word W) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (out : Slice (lam.eight.Lanes W))
  (room : Slice (lam.eight.Lanes W)) :
  Result ((Slice (lam.eight.Lanes W)) × (Slice (lam.eight.Lanes W)))
  := do
  let i ← 2#usize * lam.eight.thirty_two.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * lam.eight.thirty_two.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * lam.eight.thirty_two.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * lam.eight.thirty_two.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * lam.eight.thirty_two.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← lam.eight.halves 16#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) sums1 { «end» := lam.eight.thirty_two.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W))
      sums1 { start := lam.eight.thirty_two.H }
  let (middle1, room3) ← lam.eight.sixteen WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a1 { «end» := lam.eight.thirty_two.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b1 { «end» := lam.eight.thirty_two.H }
  let i5 ← 2#usize * lam.eight.thirty_two.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← lam.eight.sixteen WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) a1
      { start := lam.eight.thirty_two.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) b1
      { start := lam.eight.thirty_two.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * lam.eight.thirty_two.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) out2
      { start := i6 }
  let (s9, room5) ← lam.eight.sixteen WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← lam.eight.merge 16#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [seed_engine::lam::eight::sixty_four::H]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.lam.eight.sixty_four.H : Std.Usize := 32#usize

/-- [seed_engine::lam::eight::sixty_four]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.sixty_four
  {W : Type} (WordInst : lam.Word W) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (out : Slice (lam.eight.Lanes W))
  (room : Slice (lam.eight.Lanes W)) :
  Result ((Slice (lam.eight.Lanes W)) × (Slice (lam.eight.Lanes W)))
  := do
  let i ← 2#usize * lam.eight.sixty_four.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * lam.eight.sixty_four.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * lam.eight.sixty_four.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * lam.eight.sixty_four.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * lam.eight.sixty_four.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← lam.eight.halves 32#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) sums1 { «end» := lam.eight.sixty_four.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W))
      sums1 { start := lam.eight.sixty_four.H }
  let (middle1, room3) ← lam.eight.thirty_two WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a1 { «end» := lam.eight.sixty_four.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b1 { «end» := lam.eight.sixty_four.H }
  let i5 ← 2#usize * lam.eight.sixty_four.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← lam.eight.thirty_two WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) a1
      { start := lam.eight.sixty_four.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) b1
      { start := lam.eight.sixty_four.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * lam.eight.sixty_four.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) out2
      { start := i6 }
  let (s9, room5) ← lam.eight.thirty_two WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← lam.eight.merge 32#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [seed_engine::lam::eight::half::H]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.lam.eight.half.H : Std.Usize := 64#usize

/-- [seed_engine::lam::eight::half]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.half
  {W : Type} (WordInst : lam.Word W) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (out : Slice (lam.eight.Lanes W))
  (room : Slice (lam.eight.Lanes W)) :
  Result ((Slice (lam.eight.Lanes W)) × (Slice (lam.eight.Lanes W)))
  := do
  let i ← 2#usize * lam.eight.half.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * lam.eight.half.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * lam.eight.half.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * lam.eight.half.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * lam.eight.half.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← lam.eight.halves 64#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) sums1 { «end» := lam.eight.half.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W))
      sums1 { start := lam.eight.half.H }
  let (middle1, room3) ← lam.eight.sixty_four WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a1 { «end» := lam.eight.half.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b1 { «end» := lam.eight.half.H }
  let i5 ← 2#usize * lam.eight.half.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← lam.eight.sixty_four WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) a1
      { start := lam.eight.half.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) b1
      { start := lam.eight.half.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * lam.eight.half.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) out2
      { start := i6 }
  let (s9, room5) ← lam.eight.sixty_four WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← lam.eight.merge 64#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [seed_engine::lam::eight::whole::H]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.lam.eight.whole.H : Std.Usize := 128#usize

/-- [seed_engine::lam::eight::whole]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.whole
  {W : Type} (WordInst : lam.Word W) (a : Slice (lam.eight.Lanes W))
  (b : Slice (lam.eight.Lanes W)) (out : Slice (lam.eight.Lanes W))
  (room : Slice (lam.eight.Lanes W)) :
  Result ((Slice (lam.eight.Lanes W)) × (Slice (lam.eight.Lanes W)))
  := do
  let i ← 2#usize * lam.eight.whole.H
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * lam.eight.whole.H
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * lam.eight.whole.H
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out
      { «end» := i2 }
  let i3 ← 2#usize * lam.eight.whole.H
  let ((sums, room1), split_at_mut_back) ←
    core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * lam.eight.whole.H
  let ((middle, room2), split_at_mut_back1) ←
    core.slice.Slice.split_at_mut room1 i4
  let sums1 ← lam.eight.halves 128#usize WordInst a1 b1 sums
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) sums1 { «end» := lam.eight.whole.H }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W))
      sums1 { start := lam.eight.whole.H }
  let (middle1, room3) ← lam.eight.half WordInst s s1 middle room2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) a1 { «end» := lam.eight.whole.H }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) b1 { «end» := lam.eight.whole.H }
  let i5 ← 2#usize * lam.eight.whole.H
  let (s4, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out1
      { «end» := i5 }
  let (s5, room4) ← lam.eight.half WordInst s2 s3 s4 room3
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) a1
      { start := lam.eight.whole.H }
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) b1
      { start := lam.eight.whole.H }
  let out2 := index_mut_back1 s5
  let i6 ← 2#usize * lam.eight.whole.H
  let (s8, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) out2
      { start := i6 }
  let (s9, room5) ← lam.eight.half WordInst s6 s7 s8 room4
  let out3 := index_mut_back2 s9
  let out4 ← lam.eight.merge 128#usize WordInst out3 middle1
  let out5 := index_mut_back out4
  let room6 := split_at_mut_back1 (middle1, room5)
  let room7 := split_at_mut_back (sums1, room6)
  ok (out5, room7)

/-- [seed_engine::lam::eight::{impl core::ops::drop::Drop for seed_engine::lam::eight::Room<W>}::drop]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Room.Insts.CoreOpsDropDrop.drop
  {W : Type} (WordInst : lam.Word W) (self : lam.eight.Room W) :
  Result (lam.eight.Room W)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes WordInst)) self.out
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes WordInst)) self.room
  ok { out := v, room := v1 }

/-- Trait implementation: [seed_engine::lam::eight::{impl core::ops::drop::Drop for seed_engine::lam::eight::Room<W>}]
    Source: 'seed-engine/src/lam/eight.rs' -/
@[reducible]
def _root_.seed_engine.lam.eight.Room.Insts.CoreOpsDropDrop {W : Type} (WordInst : lam.Word W) :
  core.ops.drop.Drop (lam.eight.Room W) := {
  drop := lam.eight.Room.Insts.CoreOpsDropDrop.drop WordInst
}

/-- [seed_engine::lam::eight::{seed_engine::lam::eight::Room<W>}::new]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Room.new
  {W : Type} (WordInst : lam.Word W) : Result (lam.eight.Room W) := do
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let v ←
    alloc.vec.from_elem (lam.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst) l 512#usize
  let l1 ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let v1 ←
    alloc.vec.from_elem (lam.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst) l1 1024#usize
  ok { out := v, room := v1 }

/-- [seed_engine::lam::eight::{seed_engine::lam::eight::Room<W>}::add]: loop body 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.eight.Room.add_loop.body
  {W : Type} (WordInst : lam.Word W) (out : Slice (lam.eight.Lanes W))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (lam.eight.Lanes W) 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 512#usize)) (Array (lam.eight.Lanes W) 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let l ← Array.index_usize «to» i
    let l1 ← Slice.index_usize out i
    let l2 ← lam.eight.Lanes.Insts.Seed_engineLamWord.add WordInst l l1
    let a ← Array.update «to» i l2
    ok (cont (iter1, a))

/-- [seed_engine::lam::eight::{seed_engine::lam::eight::Room<W>}::add]: loop 0:
    Source: 'seed-engine/src/lam/eight.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.eight.Room.add_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Array (lam.eight.Lanes W) 512#usize)
  (out : Slice (lam.eight.Lanes W)) :
  Result (Array (lam.eight.Lanes W) 512#usize)
  := do
  loop
    (fun (iter1, to1) => lam.eight.Room.add_loop.body WordInst out iter1 to1)
    (iter, «to»)

/-- [seed_engine::lam::eight::{seed_engine::lam::eight::Room<W>}::add]:
    Source: 'seed-engine/src/lam/eight.rs' -/
def _root_.seed_engine.lam.eight.Room.add
  {W : Type} (WordInst : lam.Word W) (self : lam.eight.Room W)
  («to» : Array (lam.eight.Lanes W) 512#usize)
  (a : Array (lam.eight.Lanes W) 256#usize)
  (b : Array (lam.eight.Lanes W) 256#usize) :
  Result ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 512#usize))
  := do
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice b)
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.out)
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.room)
  let (s4, s5) ← lam.eight.whole WordInst s s1 s2 s3
  let v := deref_mut_back s4
  let out ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (lam.eight.Lanes W)) v { «end» := 512#usize }
  let v1 := deref_mut_back1 s5
  let to1 ←
    lam.eight.Room.add_loop WordInst { start := 0#usize, «end» := 512#usize }
      «to» out
  ok ({ out := v, room := v1 }, to1)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u32}::mul]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineLamWord.mul
  (self : Std.U32) (b : Std.U32) : Result Std.U32 := do
  ok (core.num.U32.wrapping_mul self b)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u32}::sub]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineLamWord.sub
  (self : Std.U32) (b : Std.U32) : Result Std.U32 := do
  ok (core.num.U32.wrapping_sub self b)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u32}::add]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineLamWord.add
  (self : Std.U32) (b : Std.U32) : Result Std.U32 := do
  ok (core.num.U32.wrapping_add self b)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u32}::wide]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineLamWord.wide (self : Std.U32) : Result Std.U64 := do
  ok (UScalar.cast .U64 self)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u32}::of]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U32.Insts.Seed_engineLamWord.of (x : Std.U64) : Result Std.U32 := do
  ok (UScalar.cast .U32 x)

/-- Trait implementation: [seed_engine::lam::{impl seed_engine::lam::Word for u32}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.U32.Insts.Seed_engineLamWord : lam.Word Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
  zeroizeDefaultIsZeroesInst := U32.Insts.ZeroizeDefaultIsZeroes
  of := U32.Insts.Seed_engineLamWord.of
  wide := U32.Insts.Seed_engineLamWord.wide
  add := U32.Insts.Seed_engineLamWord.add
  sub := U32.Insts.Seed_engineLamWord.sub
  mul := U32.Insts.Seed_engineLamWord.mul
}

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u64}::mul]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineLamWord.mul
  (self : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_mul self b)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u64}::sub]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineLamWord.sub
  (self : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_sub self b)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u64}::add]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineLamWord.add
  (self : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_add self b)

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u64}::wide]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineLamWord.wide (self : Std.U64) : Result Std.U64 := do
  ok self

/-- [seed_engine::lam::{impl seed_engine::lam::Word for u64}::of]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.U64.Insts.Seed_engineLamWord.of (x : Std.U64) : Result Std.U64 := do
  ok x

/-- Trait implementation: [seed_engine::lam::{impl seed_engine::lam::Word for u64}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.U64.Insts.Seed_engineLamWord : lam.Word Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
  zeroizeDefaultIsZeroesInst := U64.Insts.ZeroizeDefaultIsZeroes
  of := U64.Insts.Seed_engineLamWord.of
  wide := U64.Insts.Seed_engineLamWord.wide
  add := U64.Insts.Seed_engineLamWord.add
  sub := U64.Insts.Seed_engineLamWord.sub
  mul := U64.Insts.Seed_engineLamWord.mul
}

/-- [seed_engine::lam::least]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.least (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [seed_engine::lam::read]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.read_loop.body
  {W : Type} (WordInst : lam.Word W) (v : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let t ← WordInst.of i1
    let a ← Array.update out i t
    ok (cont (iter1, a))

/-- [seed_engine::lam::read]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.read_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : Slice Std.U64) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.read_loop.body WordInst v iter1 out1)
    (iter, out)

/-- [seed_engine::lam::read]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.read
  {W : Type} (WordInst : lam.Word W) (v : Slice Std.U64) :
  Result (Array W 256#usize)
  := do
  let out ← lam.zero WordInst
  let i := Slice.len v
  let i1 ← lam.least i 256#usize
  lam.read_loop WordInst { start := 0#usize, «end» := i1 } v out

/-- [seed_engine::lam::plus]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.plus_loop.body
  {W : Type} (WordInst : lam.Word W) (b : Array W 256#usize)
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

/-- [seed_engine::lam::plus]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.plus_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : Array W 256#usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.plus_loop.body WordInst b iter1 out1)
    (iter, out)

/-- [seed_engine::lam::plus]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.plus
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize)
  (b : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  lam.plus_loop WordInst { start := 0#usize, «end» := 256#usize } b a

/-- [seed_engine::lam::minus]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.minus_loop.body
  {W : Type} (WordInst : lam.Word W) (b : Array W 256#usize)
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

/-- [seed_engine::lam::minus]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.minus_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : Array W 256#usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.minus_loop.body WordInst b iter1 out1)
    (iter, out)

/-- [seed_engine::lam::minus]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.minus
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize)
  (b : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  lam.minus_loop WordInst { start := 0#usize, «end» := 256#usize } b a

/-- [seed_engine::lam::add_scaled]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_scaled_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize) (s : W)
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

/-- [seed_engine::lam::add_scaled]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_scaled_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (s : W) («to» : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, to1) => lam.add_scaled_loop.body WordInst a s iter1 to1)
    (iter, «to»)

/-- [seed_engine::lam::add_scaled]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.add_scaled
  {W : Type} (WordInst : lam.Word W) («to» : Slice W) (a : Array W 256#usize)
  (s : W) :
  Result (Slice W)
  := do
  let (to1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice W) «to»
      { «end» := 256#usize }
  let to2 ←
    lam.add_scaled_loop WordInst { start := 0#usize, «end» := 256#usize } a s
      to1
  ok (index_mut_back to2)

/-- [seed_engine::lam::add_times]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_times_loop.body
  {W : Type} {N : Std.Usize} (WordInst : lam.Word W) (x : W) (y : Slice W)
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

/-- [seed_engine::lam::add_times]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_times_loop
  {W : Type} {N : Std.Usize} (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize) (run1 : Array W N) (x : W)
  (y : Slice W) :
  Result (Array W N)
  := do
  loop
    (fun (iter1, run2) => lam.add_times_loop.body WordInst x y iter1 run2)
    (iter, run1)

/-- [seed_engine::lam::add_times]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.add_times
  {W : Type} {N : Std.Usize} (WordInst : lam.Word W) (run1 : Array W N) 
  (x : W) (y : Slice W) :
  Result (Array W N)
  := do
  lam.add_times_loop WordInst { start := 0#usize, «end» := N } run1 x y

/-- [seed_engine::lam::quarter]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.quarter_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (s : Slice W) (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (run1 : Array W 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 64#usize))
    (Array W 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some step =>
    let j ← core.hint.black_box step
    let t ← Slice.index_usize s j
    let a1 ← Slice.index_usize a j
    let i ← 64#usize * part
    let i1 ← part + 1#usize
    let i2 ← 64#usize * i1
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice W)) a1
        { start := i, «end» := i2 }
    let run2 ← lam.add_times WordInst run1 t s1
    ok (cont (iter1, run2))

/-- [seed_engine::lam::quarter]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.quarter_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Slice (Array W 256#usize)) (s : Slice W) (part : Std.Usize)
  (run1 : Array W 64#usize) :
  Result (Array W 64#usize)
  := do
  loop
    (fun (iter1, run2) => lam.quarter_loop.body WordInst a s part iter1 run2)
    (iter, run1)

/-- [seed_engine::lam::quarter]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.quarter
  {W : Type} (WordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (s : Slice W) (part : Std.Usize) :
  Result (Array W 64#usize)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let run1 := Array.repeat 64#usize t
  let i := Slice.len s
  lam.quarter_loop WordInst { start := 0#usize, «end» := i } a s part run1

/-- [seed_engine::lam::combine]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.combine_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (s : Slice W) (iter : core.ops.range.Range Std.Usize)
  (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some part =>
    let i ← 64#usize * part
    let i1 ← part + 1#usize
    let i2 ← 64#usize * i1
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice W)) out
        { start := i, «end» := i2 }
    let a1 ← lam.quarter WordInst a s part
    let s2 ← lift (Array.to_slice a1)
    let s3 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst s1 s2
    let out1 := index_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::lam::combine]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.combine_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Slice (Array W 256#usize)) (s : Slice W) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.combine_loop.body WordInst a s iter1 out1)
    (iter, out)

/-- [seed_engine::lam::combine]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.combine
  {W : Type} (WordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (s : Slice W) :
  Result (Array W 256#usize)
  := do
  let out ← lam.zero WordInst
  lam.combine_loop WordInst { start := 0#usize, «end» := 4#usize } a s out

/-- [seed_engine::lam::{impl core::clone::Clone for seed_engine::lam::Spread<W>}::clone]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Spread.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : lam.Spread W) :
  Result (lam.Spread W)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [seed_engine::lam::{impl core::clone::Clone for seed_engine::lam::Spread<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Spread.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (lam.Spread W) := {
  clone := lam.Spread.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [seed_engine::lam::{impl core::marker::Copy for seed_engine::lam::Spread<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Spread.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (lam.Spread W) := {
  cloneInst := lam.Spread.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [seed_engine::lam::{impl core::default::Default for seed_engine::lam::Spread<W>}::default]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Spread.Insts.CoreDefaultDefault.default
  {W : Type} (WordInst : lam.Word W) : Result (lam.Spread W) := do
  let t ← WordInst.coredefaultDefaultInst.default
  let a := Array.repeat 1088#usize t
  ok a

/-- Trait implementation: [seed_engine::lam::{impl core::default::Default for seed_engine::lam::Spread<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Spread.Insts.CoreDefaultDefault {W : Type} (WordInst : lam.Word W) :
  core.default.Default (lam.Spread W) := {
  default := lam.Spread.Insts.CoreDefaultDefault.default WordInst
}

/-- Trait implementation: [seed_engine::lam::{impl zeroize::DefaultIsZeroes for seed_engine::lam::Spread<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Spread.Insts.ZeroizeDefaultIsZeroes {W : Type} (WordInst : lam.Word W)
  : zeroize.DefaultIsZeroes (lam.Spread W) := {
  coremarkerCopyInst := lam.Spread.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := lam.Spread.Insts.CoreDefaultDefault WordInst
}

/-- [seed_engine::lam::cut_run]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.cut_run_loop.body
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : lam.Word W)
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

/-- [seed_engine::lam::cut_run]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.cut_run_loop
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize) (x : Slice W) (y : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, y1) => lam.cut_run_loop.body H STEP WordInst x iter1 y1)
    (iter, y)

/-- [seed_engine::lam::cut_run]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.cut_run
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : lam.Word W)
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
  lam.cut_run_loop H STEP WordInst { start := 0#usize, «end» := H } x y2

/-- [seed_engine::lam::cut]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.cut_loop.body
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : lam.Word W)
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
    let s2 ← lam.cut_run H STEP WordInst s s1
    let to1 := index_mut_back s2
    ok (cont (iter1, to1))

/-- [seed_engine::lam::cut]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.cut_loop
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize) («from» : Slice W) («to» : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, to1) => lam.cut_loop.body H STEP WordInst «from» iter1 to1)
    (iter, «to»)

/-- [seed_engine::lam::cut]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.cut
  {W : Type} (H : Std.Usize) (STEP : Std.Usize) (WordInst : lam.Word W)
  («from» : Slice W) («to» : Slice W) :
  Result (Slice W)
  := do
  let i := Slice.len «from»
  let i1 ← 2#usize * H
  let i2 ← i / i1
  lam.cut_loop H STEP WordInst { start := 0#usize, «end» := i2 } «from» «to»

/-- [seed_engine::lam::{seed_engine::lam::Spread<W>}::set]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Spread.set
  {W : Type} (WordInst : lam.Word W) (self : lam.Spread W)
  (a : Array W 256#usize) :
  Result (lam.Spread W)
  := do
  let t ← WordInst.coredefaultDefaultInst.default
  let one := Array.repeat 384#usize t
  let t1 ← WordInst.coredefaultDefaultInst.default
  let two := Array.repeat 576#usize t1
  let s ← lift (Array.to_slice a)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut one)
  let s2 ← lam.cut 128#usize 128#usize WordInst s s1
  let one1 := to_slice_mut_back s2
  let s3 ← lift (Array.to_slice one1)
  let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut two)
  let s5 ← lam.cut 64#usize 64#usize WordInst s3 s4
  let two1 := to_slice_mut_back1 s5
  let s6 ← lift (Array.to_slice two1)
  let (s7, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice W)) self
      { start := 8#usize }
  let s8 ← lam.cut 32#usize 40#usize WordInst s6 s7
  let a1 := index_mut_back s8
  ok a1

/-- [seed_engine::lam::{seed_engine::lam::Spread<W>}::of]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Spread.of
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize) :
  Result (lam.Spread W)
  := do
  let out ← lam.Spread.Insts.CoreDefaultDefault.default WordInst
  lam.Spread.set WordInst out a

/-- [seed_engine::lam::{impl core::clone::Clone for seed_engine::lam::Sum<W>}::clone]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Sum.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : lam.Sum W) :
  Result (lam.Sum W)
  := do
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 64#usize
      corecloneCloneInst) self
  ok a

/-- Trait implementation: [seed_engine::lam::{impl core::clone::Clone for seed_engine::lam::Sum<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Sum.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (lam.Sum W) := {
  clone := lam.Sum.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [seed_engine::lam::{impl core::marker::Copy for seed_engine::lam::Sum<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Sum.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (lam.Sum W) := {
  cloneInst := lam.Sum.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [seed_engine::lam::{impl core::default::Default for seed_engine::lam::Sum<W>}::default]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Sum.Insts.CoreDefaultDefault.default
  {W : Type} (WordInst : lam.Word W) : Result (lam.Sum W) := do
  let t ← WordInst.coredefaultDefaultInst.default
  let a := Array.repeat 64#usize t
  let a1 := Array.repeat 27#usize a
  ok a1

/-- Trait implementation: [seed_engine::lam::{impl core::default::Default for seed_engine::lam::Sum<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Sum.Insts.CoreDefaultDefault {W : Type} (WordInst : lam.Word W) :
  core.default.Default (lam.Sum W) := {
  default := lam.Sum.Insts.CoreDefaultDefault.default WordInst
}

/-- Trait implementation: [seed_engine::lam::{impl zeroize::DefaultIsZeroes for seed_engine::lam::Sum<W>}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Sum.Insts.ZeroizeDefaultIsZeroes {W : Type} (WordInst : lam.Word W) :
  zeroize.DefaultIsZeroes (lam.Sum W) := {
  coremarkerCopyInst := lam.Sum.Insts.CoreMarkerCopy
    WordInst.coremarkerCopyInst
  coredefaultDefaultInst := lam.Sum.Insts.CoreDefaultDefault WordInst
}

/-- [seed_engine::lam::add_eight]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_eight_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Slice W) (b : Slice W)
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
    let run2 ← lam.add_times WordInst run1 t s
    ok (cont (iter1, run2))

/-- [seed_engine::lam::add_eight]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_eight_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (run1 : Array W 40#usize) (a : Slice W) (b : Slice W) (q : Std.Usize) :
  Result (Array W 40#usize)
  := do
  loop
    (fun (iter1, run2) => lam.add_eight_loop.body WordInst a b q iter1 run2)
    (iter, run1)

/-- [seed_engine::lam::add_eight]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.add_eight
  {W : Type} (WordInst : lam.Word W) (run1 : Array W 40#usize) (a : Slice W)
  (b : Slice W) (q : Std.Usize) :
  Result (Array W 40#usize)
  := do
  lam.add_eight_loop WordInst { start := 0#usize, «end» := 8#usize } run1 a b q

/-- [seed_engine::lam::add_short]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_short_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Slice W) (b : Slice W)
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
    let run3 ← lam.add_eight WordInst run2 a b q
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

/-- [seed_engine::lam::add_short]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_short_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (sum : Array W 64#usize) (a : Slice W) (b : Slice W) :
  Result (Array W 64#usize)
  := do
  loop
    (fun (iter1, sum1) => lam.add_short_loop.body WordInst a b iter1 sum1)
    (iter, sum)

/-- [seed_engine::lam::add_short]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.add_short
  {W : Type} (WordInst : lam.Word W) (sum : Array W 64#usize) (a : Slice W)
  (b : Slice W) :
  Result (Array W 64#usize)
  := do
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) a { «end» := 32#usize }
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) b { «end» := 48#usize }
  lam.add_short_loop WordInst { start := 0#usize, «end» := 4#usize } sum a1 b1

/-- [seed_engine::lam::join_run]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.join_run_loop.body
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W) (x : Slice W)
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

/-- [seed_engine::lam::join_run]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.join_run_loop
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize) (x : Slice W) (y : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, y1) => lam.join_run_loop.body H WordInst x iter1 y1)
    (iter, y)

/-- [seed_engine::lam::join_run]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.join_run
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W) (x : Slice W)
  (y : Slice W) :
  Result (Slice W)
  := do
  let i ← 4#usize * H
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) x { «end» := i }
  let y1 ← core.slice.Slice.copy_from_slice WordInst.coremarkerCopyInst y s
  let i1 ← 2#usize * H
  lam.join_run_loop H WordInst { start := 0#usize, «end» := i1 } x y1

/-- [seed_engine::lam::join]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.join_loop.body
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W) («from» : Slice W)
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
    let s2 ← lam.join_run H WordInst s s1
    let to1 := index_mut_back s2
    ok (cont (iter1, to1))

/-- [seed_engine::lam::join]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.join_loop
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W)
  (iter : core.ops.range.Range Std.Usize) («from» : Slice W) («to» : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, to1) => lam.join_loop.body H WordInst «from» iter1 to1)
    (iter, «to»)

/-- [seed_engine::lam::join]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.join
  {W : Type} (H : Std.Usize) (WordInst : lam.Word W) («from» : Slice W)
  («to» : Slice W) :
  Result (Slice W)
  := do
  let i := Slice.len «from»
  let i1 ← 6#usize * H
  let i2 ← i / i1
  lam.join_loop H WordInst { start := 0#usize, «end» := i2 } «from» «to»

/-- [seed_engine::lam::{seed_engine::lam::Sum<W>}::add]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Sum.add_loop.body
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : lam.Sum W) (a : lam.Spread W) (b : lam.Spread W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.Sum W) ×
    (lam.Spread W) × (lam.Spread W)) (lam.Sum W))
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
    let a2 ← lam.add_short WordInst a1 s s1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3, a, b))

/-- [seed_engine::lam::{seed_engine::lam::Sum<W>}::add]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Sum.add_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : lam.Sum W) (a : lam.Spread W) (b : lam.Spread W) :
  Result (lam.Sum W)
  := do
  loop
    (fun (iter1, self1, a1, b1) => lam.Sum.add_loop.body WordInst iter1 self1
      a1 b1)
    (iter, self, a, b)

/-- [seed_engine::lam::{seed_engine::lam::Sum<W>}::add]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Sum.add
  {W : Type} (WordInst : lam.Word W) (self : lam.Sum W) (a : lam.Spread W)
  (b : lam.Spread W) :
  Result (lam.Sum W)
  := do
  lam.Sum.add_loop WordInst { start := 0#usize, «end» := 27#usize } self a b

/-- [seed_engine::lam::{seed_engine::lam::Sum<W>}::wide]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Sum.wide
  {W : Type} (WordInst : lam.Word W) (self : lam.Sum W) :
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
  let s3 ← lam.join 32#usize WordInst s1 s2
  let two1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice two1)
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut one)
  let s6 ← lam.join 64#usize WordInst s4 s5
  let one1 := to_slice_mut_back1 s6
  let s7 ← lift (Array.to_slice one1)
  let (s8, to_slice_mut_back2) ← lift (Array.to_slice_mut out)
  let s9 ← lam.join 128#usize WordInst s7 s8
  ok (to_slice_mut_back2 s9)

/-- [seed_engine::lam::{seed_engine::lam::Sum<W>}::reduce]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Sum.reduce
  {W : Type} (WordInst : lam.Word W) (self : lam.Sum W) :
  Result (Array W 256#usize)
  := do
  let a ← lam.Sum.wide WordInst self
  lam.reduce WordInst a

/-- [seed_engine::lam::times]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.times
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize)
  (b : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  let sum ← lam.Sum.Insts.CoreDefaultDefault.default WordInst
  let s ← lam.Spread.of WordInst a
  let s1 ← lam.Spread.of WordInst b
  let sum1 ← lam.Sum.add WordInst sum s s1
  lam.Sum.reduce WordInst sum1

/-- [seed_engine::lam::dot]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.dot_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (b : Slice (Array W 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : lam.Sum W) (x : lam.Spread W) (y : lam.Spread W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.Sum W) ×
    (lam.Spread W) × (lam.Spread W)) (lam.Sum W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a1 ← Slice.index_usize a i
    let x1 ← lam.Spread.set WordInst x a1
    let a2 ← Slice.index_usize b i
    let y1 ← lam.Spread.set WordInst y a2
    let sum1 ← lam.Sum.add WordInst sum x1 y1
    ok (cont (iter1, sum1, x1, y1))

/-- [seed_engine::lam::dot]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.dot_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Slice (Array W 256#usize)) (b : Slice (Array W 256#usize))
  (sum : lam.Sum W) (x : lam.Spread W) (y : lam.Spread W) :
  Result (lam.Sum W)
  := do
  loop
    (fun (iter1, sum1, x1, y1) => lam.dot_loop.body WordInst a b iter1 sum1 x1
      y1)
    (iter, sum, x, y)

/-- [seed_engine::lam::dot]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.dot
  {W : Type} (WordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (b : Slice (Array W 256#usize)) :
  Result (Array W 256#usize)
  := do
  let sum ← lam.Sum.Insts.CoreDefaultDefault.default WordInst
  let x ← lam.Spread.Insts.CoreDefaultDefault.default WordInst
  let y ← lam.Spread.Insts.CoreDefaultDefault.default WordInst
  let i := Slice.len a
  let sum1 ← lam.dot_loop WordInst { start := 0#usize, «end» := i } a b sum x y
  lam.Sum.reduce WordInst sum1

/-- [seed_engine::lam::lift]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.lift_loop.body
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : k.K) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K × (Array W
    256#usize)) (Array W 256#usize))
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

/-- [seed_engine::lam::lift]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.lift_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : k.K) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, a1, out1) => lam.lift_loop.body WordInst iter1 a1 out1)
    (iter, a, out)

/-- [seed_engine::lam::lift]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.lift
  {W : Type} (WordInst : lam.Word W) (a : k.K) :
  Result (Array W 256#usize)
  := do
  let out ← lam.zero WordInst
  lam.lift_loop WordInst { start := 0#usize, «end» := 256#usize } a out

/-- [seed_engine::lam::low]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.low_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize)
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

/-- [seed_engine::lam::low]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.low_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => lam.low_loop.body WordInst a iter1 out1)
    (iter, out)

/-- [seed_engine::lam::low]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.low
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize) : Result k.K := do
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    lam.low_loop WordInst { start := 0#usize, «end» := 256#usize } a out
  ok out1

/-- [seed_engine::lam::steps]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.steps (n : Std.Usize) : Result Std.Usize := do
  let i ← core.num.Usize.next_power_of_two n
  let i1 ← core.num.Usize.trailing_zeros i
  ok (UScalar.cast .Usize i1)

/-- [seed_engine::lam::sharpen]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.sharpen
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize)
  (h : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  let a1 ← lam.zero WordInst
  let a2 ← lam.times WordInst a h
  let rest ← lam.minus WordInst a1 a2
  let t ← Array.index_usize rest 0#usize
  let t1 ← WordInst.of 2#u64
  let t2 ← WordInst.add t t1
  let rest1 ← Array.update rest 0#usize t2
  lam.times WordInst h rest1

/-- [seed_engine::lam::inverse]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.inverse_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ => let out1 ← lam.sharpen WordInst a out
              ok (cont (iter1, out1))

/-- [seed_engine::lam::inverse]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.inverse_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.inverse_loop.body WordInst a iter1 out1)
    (iter, out)

/-- [seed_engine::lam::inverse]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.inverse
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize) (n : Std.Usize) :
  Result (Array W 256#usize)
  := do
  let k1 ← lam.low WordInst a
  let k2 ← k.K.inverse k1
  let out ← lam.lift WordInst k2
  let i ← lam.steps n
  lam.inverse_loop WordInst { start := 0#usize, «end» := i } a out

/-- [seed_engine::lam::modulus]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.modulus_loop.body
  {W : Type} (WordInst : lam.Word W) (i : Std.Usize) (i1 : Std.U8)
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
    let a ← lam.times WordInst slope z
    let slope1 ← lam.plus WordInst a value
    let value1 ← lam.times WordInst value z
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

/-- [seed_engine::lam::modulus]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.modulus_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.U8) (z : Array W 256#usize)
  (value : Array W 256#usize) (slope : Array W 256#usize) :
  Result ((Array W 256#usize) × (Array W 256#usize))
  := do
  loop
    (fun (iter1, value1, slope1) => lam.modulus_loop.body WordInst i i1 z iter1
      value1 slope1)
    (iter, value, slope)

/-- [seed_engine::lam::modulus]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.modulus
  {W : Type} (WordInst : lam.Word W) (e : small.Small) (z : Array W 256#usize)
  :
  Result ((Array W 256#usize) × (Array W 256#usize))
  := do
  let slope ← lam.zero WordInst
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
  lam.modulus_loop WordInst { start := 1#usize, «end» := e.m } e.m e.low z a a1

/-- [seed_engine::lam::powers]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.powers_loop0.body
  {W : Type} (WordInst : lam.Word W) (e : small.Small)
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
    let (value, slope) ← lam.modulus WordInst e z
    let h1 ← lam.sharpen WordInst slope h
    let a ← lam.times WordInst value h1
    let z1 ← lam.minus WordInst z a
    ok (cont (iter1, z1, h1))

/-- [seed_engine::lam::powers]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.powers_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (e : small.Small) (z : Array W 256#usize) (h : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, z1, h1) => lam.powers_loop0.body WordInst e iter1 z1 h1)
    (iter, z, h)

/-- [seed_engine::lam::powers]: loop body 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.powers_loop1.body
  {W : Type} (WordInst : lam.Word W) (z : Array W 256#usize)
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
    let a1 ← lam.times WordInst a z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out c
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [seed_engine::lam::powers]: loop 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.powers_loop1
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (z : Array W 256#usize) (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => lam.powers_loop1.body WordInst z iter1 out1)
    (iter, out)

/-- [seed_engine::lam::powers]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.powers
  {W : Type} (WordInst : lam.Word W) (e : small.Small) (n : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let a ← k.K.powers e
  let k1 ← Array.index_usize a 1#usize
  let z ← lam.lift WordInst k1
  let (_, a1) ← lam.modulus WordInst e z
  let k2 ← lam.low WordInst a1
  let k3 ← k.K.inverse k2
  let h ← lam.lift WordInst k3
  let i ← lam.steps n
  let z1 ← lam.powers_loop0 WordInst { start := 0#usize, «end» := i } e z h
  let a2 ← lam.zero WordInst
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      WordInst.coremarkerCopyInst.cloneInst) a2 e.m
  let t ← WordInst.of 1#u64
  let (a3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
      256#usize)) out 0#usize
  let a4 ← Array.update a3 0#usize t
  let v := index_mut_back a4
  lam.powers_loop1 WordInst { start := 1#usize, «end» := e.m } z1 v

/-- [seed_engine::lam::turned]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.turned_loop.body
  {W : Type} (WordInst : lam.Word W) (s : Slice Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let t ← WordInst.coredefaultDefaultInst.default
    let i1 ← i + 1#usize
    let i2 ← 256#usize * i1
    let i3 ← i2 - a
    let i4 ← Slice.index_usize s i3
    let t1 ← WordInst.of i4
    let t2 ← WordInst.sub t t1
    let a1 ← Array.update out a t2
    ok (cont (iter1, a1))

/-- [seed_engine::lam::turned]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.turned_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (s : Slice Std.U64) (i : Std.Usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.turned_loop.body WordInst s i iter1 out1)
    (iter, out)

/-- [seed_engine::lam::turned]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.turned
  {W : Type} (WordInst : lam.Word W) (s : Slice Std.U64) (i : Std.Usize)
  (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  let i1 ← 256#usize * i
  let i2 ← Slice.index_usize s i1
  let t ← WordInst.of i2
  let a ← Array.update out 0#usize t
  lam.turned_loop WordInst { start := 1#usize, «end» := 256#usize } s i a

/-- [seed_engine::lam::copies]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.copies_loop.body
  {W : Type} (WordInst : lam.Word W) (part : Slice Std.U64)
  («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (left : Array (lam.eight.Lanes W) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 256#usize)) (Array (lam.eight.Lanes W) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some a =>
    let (l, index_mut_back) ← Array.index_mut_usize left a
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice W)) l
        { start := «from», «end» := «to» }
    let i ← Slice.index_usize part a
    let t ← WordInst.of i
    let s1 ← core.slice.Slice.fill WordInst.coremarkerCopyInst.cloneInst s t
    let a1 := index_mut_back1 s1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::lam::copies]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.copies_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (left : Array (lam.eight.Lanes W) 256#usize) (part : Slice Std.U64)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, left1) => lam.copies_loop.body WordInst part «from» «to» iter1
      left1)
    (iter, left)

/-- [seed_engine::lam::copies]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.copies
  {W : Type} (WordInst : lam.Word W)
  (left : Array (lam.eight.Lanes W) 256#usize) (part : Slice Std.U64)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  lam.copies_loop WordInst { start := 0#usize, «end» := 256#usize } left part
    «from» «to»

/-- [seed_engine::lam::lay]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.lay_loop.body
  {W : Type} (WordInst : lam.Word W) (x : Slice Std.U64) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (left : Array (lam.eight.Lanes W) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 256#usize)) (Array (lam.eight.Lanes W) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some t =>
    let i ← 256#usize * t
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := 256#usize }
    let i1 ← t * m
    let i2 ← t + 1#usize
    let i3 ← i2 * m
    let left1 ← lam.copies WordInst left s1 i1 i3
    ok (cont (iter1, left1))

/-- [seed_engine::lam::lay]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.lay_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (left : Array (lam.eight.Lanes W) 256#usize) (x : Slice Std.U64)
  (m : Std.Usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, left1) => lam.lay_loop.body WordInst x m iter1 left1)
    (iter, left)

/-- [seed_engine::lam::lay]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.lay
  {W : Type} (WordInst : lam.Word W)
  (left : Array (lam.eight.Lanes W) 256#usize) (x : Slice Std.U64)
  (m : Std.Usize) (len : Std.Usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  lam.lay_loop WordInst { start := 0#usize, «end» := len } left x m

/-- [seed_engine::lam::meet]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.meet_loop.body
  {W : Type} (WordInst : lam.Word W) (x : Slice Std.U64)
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize)
  (n : Std.Usize) (side : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (lam.eight.Lanes W) 512#usize)
  (left : Array (lam.eight.Lanes W) 256#usize) (room : lam.eight.Room W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 512#usize) × (Array (lam.eight.Lanes W) 256#usize) ×
    (lam.eight.Room W)) ((Array (lam.eight.Lanes W) 512#usize) × (Array
    (lam.eight.Lanes W) 256#usize) × (lam.eight.Room W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, left, room))
  | some call =>
    let i ← 256#usize * side
    let i1 ← i * call
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i1 }
    let i2 ← side * call
    let i3 ← n - i2
    let i4 ← lam.least i3 side
    let left1 ← lam.lay WordInst left s m i4
    let a ← Slice.index_usize right call
    let (room1, sum1) ← lam.eight.Room.add WordInst room sum left1 a
    ok (cont (iter1, sum1, left1, room1))

/-- [seed_engine::lam::meet]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.meet_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (lam.eight.Lanes W) 512#usize) (x : Slice Std.U64)
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize)
  (left : Array (lam.eight.Lanes W) 256#usize) (room : lam.eight.Room W)
  (n : Std.Usize) (side : Std.Usize) :
  Result ((Array (lam.eight.Lanes W) 512#usize) × (Array (lam.eight.Lanes W)
    256#usize) × (lam.eight.Room W))
  := do
  loop
    (fun (iter1, sum1, left1, room1) => lam.meet_loop.body WordInst x right m n
      side iter1 sum1 left1 room1)
    (iter, sum, left, room)

/-- [seed_engine::lam::meet]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.meet
  {W : Type} (WordInst : lam.Word W)
  (sum : Array (lam.eight.Lanes W) 512#usize) (x : Slice Std.U64)
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize)
  (left : Array (lam.eight.Lanes W) 256#usize) (room : lam.eight.Room W) :
  Result ((Array (lam.eight.Lanes W) 512#usize) × (Array (lam.eight.Lanes W)
    256#usize) × (lam.eight.Room W))
  := do
  let i := Slice.len x
  let n ← i / 256#usize
  let side ← 8#usize / m
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sum)
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let s1 ←
    core.slice.Slice.fill (lam.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst) s l
  let i1 := Slice.len right
  let sum1 := to_slice_mut_back s1
  lam.meet_loop WordInst { start := 0#usize, «end» := i1 } sum1 x right m left
    room n side

/-- [seed_engine::lam::add_lanes]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_lanes_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Std.Usize) (c : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array W 256#usize)) (both : lam.eight.Lanes W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize)) × (lam.eight.Lanes W)) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ← j % m
    let i1 ← c + i
    let a1 ← Slice.index_usize rows i1
    let t ← Array.index_usize a1 a
    let t1 ← Array.index_usize both j
    let t2 ← WordInst.add t t1
    let i2 ← j % m
    let i3 ← c + i2
    let (a2, index_mut_back) ← Slice.index_mut_usize rows i3
    let a3 ← Array.update a2 a t2
    let s := index_mut_back a3
    ok (cont (iter1, s, both))

/-- [seed_engine::lam::add_lanes]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_lanes_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array W 256#usize)) (both : lam.eight.Lanes W) (a : Std.Usize)
  (c : Std.Usize) (m : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, rows1, both1) => lam.add_lanes_loop.body WordInst a c m iter1
      rows1 both1)
    (iter, rows, both)

/-- [seed_engine::lam::add_lanes]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.add_lanes
  {W : Type} (WordInst : lam.Word W) (rows : Slice (Array W 256#usize))
  (both : lam.eight.Lanes W) (a : Std.Usize) (c : Std.Usize) (m : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  lam.add_lanes_loop WordInst { start := 0#usize, «end» := 8#usize } rows both
    a c m

/-- [seed_engine::lam::gather]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.gather_loop.body
  {W : Type} (WordInst : lam.Word W)
  (sum : Array (lam.eight.Lanes W) 512#usize) (c : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some a =>
    let l ← Array.index_usize sum a
    let i ← 256#usize + a
    let l1 ← Array.index_usize sum i
    let l2 ← lam.eight.Lanes.Insts.Seed_engineLamWord.sub WordInst l l1
    let rows1 ← lam.add_lanes WordInst rows l2 a c m
    ok (cont (iter1, rows1))

/-- [seed_engine::lam::gather]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.gather_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array W 256#usize))
  (sum : Array (lam.eight.Lanes W) 512#usize) (c : Std.Usize) (m : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, rows1) => lam.gather_loop.body WordInst sum c m iter1 rows1)
    (iter, rows)

/-- [seed_engine::lam::gather]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.gather
  {W : Type} (WordInst : lam.Word W) (rows : Slice (Array W 256#usize))
  (sum : Array (lam.eight.Lanes W) 512#usize) (c : Std.Usize) (m : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  lam.gather_loop WordInst { start := 0#usize, «end» := 256#usize } rows sum c
    m

/-- [seed_engine::lam::write]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.write_loop.body
  {W : Type} (WordInst : lam.Word W) («at» : Std.Usize)
  (row : Array W 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let t ← Array.index_usize row a
    let i ← WordInst.wide t
    let i1 ← «at» + a
    let s ← Slice.update out i1 i
    ok (cont (iter1, s))

/-- [seed_engine::lam::write]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.write_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) («at» : Std.Usize) (row : Array W 256#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => lam.write_loop.body WordInst «at» row iter1 out1)
    (iter, out)

/-- [seed_engine::lam::write]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.write
  {W : Type} (WordInst : lam.Word W) (out : Slice Std.U64) («at» : Std.Usize)
  (row : Array W 256#usize) :
  Result (Slice Std.U64)
  := do
  lam.write_loop WordInst { start := 0#usize, «end» := 256#usize } out «at» row

/-- [seed_engine::lam::sub_low]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.sub_low_loop.body
  {W : Type} (WordInst : lam.Word W) (i : Std.U8) (top : Array W 256#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some c =>
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u8)
    if i2 = 1#u8
    then
      let i3 ← «at» + c
      let a ← Slice.index_usize rows i3
      let a1 ← lam.minus WordInst a top
      let i4 ← «at» + c
      let s ← Slice.update rows i4 a1
      ok (cont (iter1, s))
    else ok (cont (iter1, rows))

/-- [seed_engine::lam::sub_low]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.sub_low_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.U8) (rows : Slice (Array W 256#usize)) (top : Array W 256#usize)
  («at» : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, rows1) => lam.sub_low_loop.body WordInst i top «at» iter1
      rows1)
    (iter, rows)

/-- [seed_engine::lam::sub_low]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.sub_low
  {W : Type} (WordInst : lam.Word W) (e : small.Small)
  (rows : Slice (Array W 256#usize)) (top : Array W 256#usize)
  («at» : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  lam.sub_low_loop WordInst { start := 0#usize, «end» := e.m } e.low rows top
    «at»

/-- [seed_engine::lam::lower]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.lower_loop.body
  {W : Type} (WordInst : lam.Word W) (i : Std.Usize) (i1 : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k1 =>
    let i2 ← 2#usize * i
    let i3 ← i2 - 2#usize
    let i4 ← i3 - k1
    let top ← Slice.index_usize rows i4
    let i5 ← i - 2#usize
    let i6 ← i5 - k1
    let rows1 ← lam.sub_low WordInst { m := i, low := i1 } rows top i6
    ok (cont (iter1, rows1))

/-- [seed_engine::lam::lower]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.lower_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.U8) (rows : Slice (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, rows1) => lam.lower_loop.body WordInst i i1 iter1 rows1)
    (iter, rows)

/-- [seed_engine::lam::lower]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.lower
  {W : Type} (WordInst : lam.Word W) (e : small.Small)
  (rows : Slice (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  let i ← e.m - 1#usize
  lam.lower_loop WordInst { start := 0#usize, «end» := i } e.m e.low rows

/-- [seed_engine::lam::star_on]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.star_on_loop0.body
  {W : Type} (WordInst : lam.Word W) (m : Std.Usize) (s : Slice Std.U64)
  (n : Std.Usize) (side : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (rows : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array W 256#usize)))
    ((alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (right, rows))
  | some i =>
    let d ← i / n
    let l ← i % n
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) rows 0#usize
    let a1 ← lam.turned WordInst s i a
    let i1 ← l / side
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 256#usize)) right i1
    let i2 ← l % side
    let i3 ← i2 * m
    let i4 ← i3 + d
    let rows1 := index_mut_back a1
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) rows1 0#usize
    let a4 ← lam.eight.put WordInst a2 i4 a3
    let right1 := index_mut_back1 a4
    ok (cont (iter1, right1, rows1))

/-- [seed_engine::lam::star_on]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.star_on_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (s : Slice Std.U64) (n : Std.Usize) (side : Std.Usize)
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (rows : alloc.vec.Vec (Array W 256#usize)) :
  Result ((alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) ×
    (alloc.vec.Vec (Array W 256#usize)))
  := do
  loop
    (fun (iter1, right1, rows1) => lam.star_on_loop0.body WordInst m s n side
      iter1 right1 rows1)
    (iter, right, rows)

/-- [seed_engine::lam::star_on]: loop body 2:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.star_on_loop1_loop0.body
  {W : Type} (WordInst : lam.Word W) (m : Std.Usize) (x : Slice Std.U64)
  (n : Std.Usize) (count : Std.Usize)
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : lam.eight.Room W)
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (rows : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 512#usize)) × (alloc.vec.Vec (Array W
    256#usize))) ((lam.eight.Room W) × (alloc.vec.Vec (Array (lam.eight.Lanes
    W) 256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, left, sum, rows))
  | some c =>
    let i ← n * count
    let i1 ← i * c
    let i2 ← 256#usize * n
    let i3 ← i2 * g
    let i4 ← i1 + i3
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i4 }
    let i5 ← 256#usize * n
    let run1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := i5 }
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 512#usize)) sum 0#usize
    let s1 := alloc.vec.Vec.deref right
    let (a1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 256#usize)) left 0#usize
    let (a2, a3, room1) ← lam.meet WordInst a run1 s1 m a1 room
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let sum1 := index_mut_back a2
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 512#usize)) sum1 0#usize
    let s3 ← lam.gather WordInst s2 a4 c m
    let rows1 := deref_mut_back s3
    let left1 := index_mut_back1 a3
    ok (cont (iter1, room1, left1, sum1, rows1))

/-- [seed_engine::lam::star_on]: loop 2:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.star_on_loop1_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (x : Slice Std.U64) (n : Std.Usize) (count : Std.Usize)
  (room : lam.eight.Room W)
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (rows : alloc.vec.Vec (Array W 256#usize)) (g : Std.Usize) :
  Result ((lam.eight.Room W) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array W 256#usize)))
  := do
  loop
    (fun (iter1, room1, left1, sum1, rows1) => lam.star_on_loop1_loop0.body
      WordInst m x n count right g iter1 room1 left1 sum1 rows1)
    (iter, room, left, sum, rows)

/-- [seed_engine::lam::star_on]: loop body 3:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.star_on_loop1_loop1.body
  {W : Type} (WordInst : lam.Word W) (count : Std.Usize)
  (rows : alloc.vec.Vec (Array W 256#usize)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← c * count
    let i1 ← 256#usize * g
    let i2 ← i + i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) rows c
    let s1 ← lam.write WordInst s i2 a
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::lam::star_on]: loop 3:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.star_on_loop1_loop1
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (rows : alloc.vec.Vec (Array W 256#usize)) (g : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => lam.star_on_loop1_loop1.body WordInst count rows g
      iter1 out1)
    (iter, out)

/-- [seed_engine::lam::star_on]: loop body 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.star_on_loop1.body
  {W : Type} (WordInst : lam.Word W) (m : Std.Usize) (i : Std.U8)
  (x : Slice Std.U64) (n : Std.Usize) (count : Std.Usize)
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (iter : core.ops.range.Range Std.Usize) (room : lam.eight.Room W)
  (out : alloc.vec.Vec Std.U64)
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (rows : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array W 256#usize))) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 512#usize)) × (alloc.vec.Vec (Array W
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, left, sum, rows))
  | some g =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let a ← lam.zero WordInst
    let s1 ←
      core.slice.Slice.fill (core.clone.CloneArray 256#usize
        WordInst.coremarkerCopyInst.cloneInst) s a
    let rows1 := deref_mut_back s1
    let (room1, left1, sum1, rows2) ←
      lam.star_on_loop1_loop0 WordInst { start := 0#usize, «end» := m } m x n
        count room right left sum rows1 g
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut rows2)
    let s3 ← lam.lower WordInst { m, low := i } s2
    let rows3 := deref_mut_back1 s3
    let out1 ←
      lam.star_on_loop1_loop1 WordInst { start := 0#usize, «end» := m } count
        out rows3 g
    ok (cont (iter1, room1, out1, left1, sum1, rows3))

/-- [seed_engine::lam::star_on]: loop 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.star_on_loop1
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (i : Std.U8) (x : Slice Std.U64) (n : Std.Usize)
  (count : Std.Usize) (room : lam.eight.Room W) (out : alloc.vec.Vec Std.U64)
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (rows : alloc.vec.Vec (Array W 256#usize)) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array W 256#usize)))
  := do
  loop
    (fun (iter1, room1, out1, left1, sum1, rows1) => lam.star_on_loop1.body
      WordInst m i x n count right iter1 room1 out1 left1 sum1 rows1)
    (iter, room, out, left, sum, rows)

/-- [seed_engine::lam::star_on]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.star_on
  {W : Type} (WordInst : lam.Word W) (e : small.Small) (x : Slice Std.U64)
  (s : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len s
  let i1 ← i / e.m
  let n ← i1 / 256#usize
  let i2 := Slice.len x
  let i3 ← i2 / e.m
  let count ← i3 / n
  let room ← lam.eight.Room.new WordInst
  let side ← 8#usize / e.m
  let i4 ← e.m * count
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i4
  let a ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord WordInst)
  let i5 ← core.num.Usize.div_ceil n side
  let right ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst)) a i5
  let a1 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord WordInst)
  let left ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst)) a1 1#usize
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      WordInst.coredefaultDefaultInst
  let a2 := Array.repeat 512#usize l
  let sum ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      WordInst.coremarkerCopyInst.cloneInst)) a2 1#usize
  let a3 ← lam.zero WordInst
  let i6 ← 2#usize * e.m
  let i7 ← i6 - 1#usize
  let rows ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      WordInst.coremarkerCopyInst.cloneInst) a3 i7
  let i8 ← n * e.m
  let (right1, rows1) ←
    lam.star_on_loop0 WordInst { start := 0#usize, «end» := i8 } e.m s n side
      right rows
  let i9 ← count / 256#usize
  let (out1, left1, sum1, rows2) ←
    lam.star_on_loop1 WordInst { start := 0#usize, «end» := i9 } e.m 
      e.low x n count room out right1 left sum rows1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes WordInst))) right1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes WordInst))) left1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      512#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes WordInst))) sum1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket WordInst.zeroizeDefaultIsZeroesInst))
      rows2
  ok out1

/-- [seed_engine::lam::planes]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.planes_loop.body
  {W : Type} (WordInst : lam.Word W) (points : Slice Std.U64)
  (group : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * count
    let i1 ← 256#usize * group
    let i2 ← i + i1
    let i3 ← c + 1#usize
    let i4 ← i3 * count
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) points { start := i2, «end» := i4 }
    let a ← lam.read WordInst s
    let s1 ← Slice.update out c a
    ok (cont (iter1, s1))

/-- [seed_engine::lam::planes]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.planes_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (points : Slice Std.U64) (group : Std.Usize)
  (out : Slice (Array W 256#usize)) (count : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => lam.planes_loop.body WordInst points group count
      iter1 out1)
    (iter, out)

/-- [seed_engine::lam::planes]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.planes
  {W : Type} (WordInst : lam.Word W) (points : Slice Std.U64)
  (group : Std.Usize) (out : Slice (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  let i := Slice.len points
  let i1 := Slice.len out
  let count ← i / i1
  let i2 := Slice.len out
  lam.planes_loop WordInst { start := 0#usize, «end» := i2 } points group out
    count

/-- [seed_engine::lam::add_each]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_each_loop.body
  {W : Type} (WordInst : lam.Word W) (x : Array W 256#usize)
  (y : Array W 256#usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some a =>
    let t ← Array.index_usize «to» a
    let t1 ← Array.index_usize x a
    let t2 ← Array.index_usize y a
    let t3 ← WordInst.mul t1 t2
    let t4 ← WordInst.add t t3
    let a1 ← Array.update «to» a t4
    ok (cont (iter1, a1))

/-- [seed_engine::lam::add_each]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_each_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Array W 256#usize) (x : Array W 256#usize) (y : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, to1) => lam.add_each_loop.body WordInst x y iter1 to1)
    (iter, «to»)

/-- [seed_engine::lam::add_each]:
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.add_each
  {W : Type} (WordInst : lam.Word W) («to» : Array W 256#usize)
  (x : Array W 256#usize) (y : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  lam.add_each_loop WordInst { start := 0#usize, «end» := 256#usize } «to» x y

/-- [seed_engine::lam::add_products]: loop body 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_products_loop0_loop0.body
  {W : Type} (WordInst : lam.Word W) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some d =>
    let i ← c + d
    let (a, index_mut_back) ← Slice.index_mut_usize «to» i
    let a1 ← Slice.index_usize x c
    let a2 ← Slice.index_usize y d
    let a3 ← lam.add_each WordInst a a1 a2
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [seed_engine::lam::add_products]: loop 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_products_loop0_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array W 256#usize)) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) (c : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, to1) => lam.add_products_loop0_loop0.body WordInst x y c iter1
      to1)
    (iter, «to»)

/-- [seed_engine::lam::add_products]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_products_loop0.body
  {W : Type} (WordInst : lam.Word W) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i := Slice.len y
    let to1 ←
      lam.add_products_loop0_loop0 WordInst { start := 0#usize, «end» := i }
        «to» x y c
    ok (cont (iter1, to1))

/-- [seed_engine::lam::add_products]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_products_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array W 256#usize)) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, to1) => lam.add_products_loop0.body WordInst x y iter1 to1)
    (iter, «to»)

/-- [seed_engine::lam::add_products]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.add_products
  {W : Type} (WordInst : lam.Word W) («to» : Slice (Array W 256#usize))
  (x : Slice (Array W 256#usize)) (y : Slice (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  let i := Slice.len x
  lam.add_products_loop0 WordInst { start := 0#usize, «end» := i } «to» x y

/-- [seed_engine::lam::add_row]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.add_row_loop.body
  {W : Type} (WordInst : lam.Word W) (row : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plane)
  | some i =>
    let i1 ← Slice.index_usize plane i
    let t ← Array.index_usize row i
    let i2 ← WordInst.wide t
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update plane i i3
    ok (cont (iter1, s))

/-- [seed_engine::lam::add_row]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.add_row_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (plane : Slice Std.U64) (row : Array W 256#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, plane1) => lam.add_row_loop.body WordInst row iter1 plane1)
    (iter, plane)

/-- [seed_engine::lam::add_row]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.add_row
  {W : Type} (WordInst : lam.Word W) (plane : Slice Std.U64)
  (row : Array W 256#usize) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len plane
  let i1 ← lam.least i 256#usize
  lam.add_row_loop WordInst { start := 0#usize, «end» := i1 } plane row

/-- [seed_engine::lam::product_on]: loop body 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.product_on_loop0_loop0.body
  {W : Type} (WordInst : lam.Word W) (count : Std.Usize)
  (rows : alloc.vec.Vec (Array W 256#usize)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * count
    let i1 ← 256#usize * g
    let i2 ← i + i1
    let i3 ← c + 1#usize
    let i4 ← i3 * count
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
        { start := i2, «end» := i4 }
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) rows c
    let s1 ← lam.add_row WordInst s a
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::lam::product_on]: loop 1:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.product_on_loop0_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) (count : Std.Usize)
  (rows : alloc.vec.Vec (Array W 256#usize)) (g : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => lam.product_on_loop0_loop0.body WordInst count rows g
      iter1 out1)
    (iter, out)

/-- [seed_engine::lam::product_on]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.product_on_loop0.body
  {W : Type} (WordInst : lam.Word W) (m : Std.Usize) (i : Std.U8)
  (x : Slice Std.U64) (y : Slice Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (rows : alloc.vec.Vec (Array W 256#usize))
  (a : alloc.vec.Vec (Array W 256#usize))
  (b : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)) ×
    (alloc.vec.Vec (Array W 256#usize))) ((Slice Std.U64) × (alloc.vec.Vec
    (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec
    (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, rows, a, b))
  | some g =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let s1 ← lam.planes WordInst x g s
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut b)
    let s3 ← lam.planes WordInst y g s2
    let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut rows)
    let a1 ← lam.zero WordInst
    let s5 ←
      core.slice.Slice.fill (core.clone.CloneArray 256#usize
        WordInst.coremarkerCopyInst.cloneInst) s4 a1
    let rows1 := deref_mut_back2 s5
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut rows1)
    let a2 := deref_mut_back s1
    let s7 := alloc.vec.Vec.deref a2
    let b1 := deref_mut_back1 s3
    let s8 := alloc.vec.Vec.deref b1
    let s9 ← lam.add_products WordInst s6 s7 s8
    let rows2 := deref_mut_back3 s9
    let (s10, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut rows2)
    let s11 ← lam.lower WordInst { m, low := i } s10
    let rows3 := deref_mut_back4 s11
    let out1 ←
      lam.product_on_loop0_loop0 WordInst { start := 0#usize, «end» := m } out
        count rows3 g
    ok (cont (iter1, out1, rows3, a2, b1))

/-- [seed_engine::lam::product_on]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.product_on_loop0
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (i : Std.U8) (out : Slice Std.U64) (x : Slice Std.U64)
  (y : Slice Std.U64) (count : Std.Usize)
  (rows : alloc.vec.Vec (Array W 256#usize))
  (a : alloc.vec.Vec (Array W 256#usize))
  (b : alloc.vec.Vec (Array W 256#usize)) :
  Result ((Slice Std.U64) × (alloc.vec.Vec (Array W 256#usize)) ×
    (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)))
  := do
  loop
    (fun (iter1, out1, rows1, a1, b1) => lam.product_on_loop0.body WordInst m i
      x y count iter1 out1 rows1 a1 b1)
    (iter, out, rows, a, b)

/-- [seed_engine::lam::product_on]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.product_on
  {W : Type} (WordInst : lam.Word W) (e : small.Small) (out : Slice Std.U64)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  let count ← i / e.m
  let a ← lam.zero WordInst
  let i1 ← 2#usize * e.m
  let i2 ← i1 - 1#usize
  let rows ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      WordInst.coremarkerCopyInst.cloneInst) a i2
  let a1 ← lam.zero WordInst
  let a2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      WordInst.coremarkerCopyInst.cloneInst) a1 e.m
  let a3 ← lam.zero WordInst
  let b ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      WordInst.coremarkerCopyInst.cloneInst) a3 e.m
  let i3 ← core.num.Usize.div_ceil count 256#usize
  let (out1, rows1, a4, b1) ←
    lam.product_on_loop0 WordInst { start := 0#usize, «end» := i3 } e.m 
      e.low out x y count rows a2 b
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket WordInst.zeroizeDefaultIsZeroesInst))
      rows1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket WordInst.zeroizeDefaultIsZeroesInst))
      a4
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket WordInst.zeroizeDefaultIsZeroesInst))
      b1
  ok out1

/-- [seed_engine::lam::add_product]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.add_product
  (e : small.Small) (out : Slice Std.U64) (x : Slice Std.U64)
  (y : Slice Std.U64) (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  if n <= 32#usize
  then lam.product_on U32.Insts.Seed_engineLamWord e out x y
  else lam.product_on U64.Insts.Seed_engineLamWord e out x y

/-- [seed_engine::lam::star]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.star
  (e : small.Small) (x : Slice Std.U64) (s : Slice Std.U64) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let b ← core.slice.Slice.is_empty s
  massert (¬ b)
  let i := Slice.len s
  let i1 ← 256#usize * e.m
  let b1 ← core.num.Usize.is_multiple_of i i1
  massert b1
  let i2 := Slice.len x
  let i3 := Slice.len s
  let b2 ← core.num.Usize.is_multiple_of i2 i3
  massert b2
  if n <= 32#usize
  then lam.star_on U32.Insts.Seed_engineLamWord e x s
  else lam.star_on U64.Insts.Seed_engineLamWord e x s

/-- [seed_engine::lam::{impl core::clone::Clone for seed_engine::lam::Lam}::clone]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.CoreCloneClone.clone (self : lam.Lam) : Result lam.Lam := do
  ok self

/-- Trait implementation: [seed_engine::lam::{impl core::clone::Clone for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam.Insts.CoreCloneClone : core.clone.Clone lam.Lam := {
  clone := lam.Lam.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::lam::{impl core::marker::Copy for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam.Insts.CoreMarkerCopy : core.marker.Copy lam.Lam := {
  cloneInst := lam.Lam.Insts.CoreCloneClone
}

/-- [seed_engine::lam::{seed_engine::lam::Lam}::ZERO]
    Source: 'seed-engine/src/lam.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.lam.Lam.ZERO : lam.Lam := let a := Array.repeat 256#usize 0#u64
                                                 a

/-- [seed_engine::lam::{impl core::default::Default for seed_engine::lam::Lam}::default]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.CoreDefaultDefault.default : Result lam.Lam := do
  ok lam.Lam.ZERO

/-- Trait implementation: [seed_engine::lam::{impl core::default::Default for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam.Insts.CoreDefaultDefault : core.default.Default lam.Lam := {
  default := lam.Lam.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::lam::{impl zeroize::DefaultIsZeroes for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes lam.Lam := {
  coremarkerCopyInst := lam.Lam.Insts.CoreMarkerCopy
  coredefaultDefaultInst := lam.Lam.Insts.CoreDefaultDefault
}

/-- [seed_engine::lam::{seed_engine::lam::Lam}::of]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.of_loop.body
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Array.index_usize a i
    let i1 ← WordInst.wide t
    let i2 ← 1#u64 <<< n
    let i3 ← i2 - 1#u64
    let i4 ← lift (i1 &&& i3)
    let a1 ← Array.update out i i4
    ok (cont (iter1, a1))

/-- [seed_engine::lam::{seed_engine::lam::Lam}::of]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.of_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Array W 256#usize) (n : Std.Usize) (out : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.Lam.of_loop.body WordInst a n iter1 out1)
    (iter, out)

/-- [seed_engine::lam::{seed_engine::lam::Lam}::of]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.of
  {W : Type} (WordInst : lam.Word W) (a : Array W 256#usize) (n : Std.Usize) :
  Result lam.Lam
  := do
  let out := Array.repeat 256#usize 0#u64
  let out1 ←
    lam.Lam.of_loop WordInst { start := 0#usize, «end» := 256#usize } a n out
  ok out1

/-- [seed_engine::lam::pack_on]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.pack_on_loop.body
  {W : Type} (WordInst : lam.Word W) (z : Slice lam.Lam)
  (planes : Slice Std.U64) (count : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : lam.Sum W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.Sum W)) (lam.Sum
    W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← c * count
    let i1 ← i + «at»
    let i2 ← c + 1#usize
    let i3 ← i2 * count
    let plane ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) planes { start := i1, «end» := i3 }
    let l ← Slice.index_usize z c
    let s ← lift (Array.to_slice l)
    let a ← lam.read WordInst s
    let s1 ← lam.Spread.of WordInst a
    let a1 ← lam.read WordInst plane
    let s2 ← lam.Spread.of WordInst a1
    let sum1 ← lam.Sum.add WordInst sum s1 s2
    ok (cont (iter1, sum1))

/-- [seed_engine::lam::pack_on]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.pack_on_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (z : Slice lam.Lam) (planes : Slice Std.U64) (count : Std.Usize)
  («at» : Std.Usize) (sum : lam.Sum W) :
  Result (lam.Sum W)
  := do
  loop
    (fun (iter1, sum1) => lam.pack_on_loop.body WordInst z planes count «at»
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::lam::pack_on]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.pack_on
  {W : Type} (WordInst : lam.Word W) (z : Slice lam.Lam)
  (planes : Slice Std.U64) (count : Std.Usize) («at» : Std.Usize)
  (n : Std.Usize) :
  Result lam.Lam
  := do
  let sum ← lam.Sum.Insts.CoreDefaultDefault.default WordInst
  let i := Slice.len z
  let sum1 ←
    lam.pack_on_loop WordInst { start := 0#usize, «end» := i } z planes count
      «at» sum
  let a ← lam.Sum.reduce WordInst sum1
  lam.Lam.of WordInst a n

/-- [seed_engine::lam::powers_on]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.powers_on_loop.body
  {W : Type} (WordInst : lam.Word W) (n : Std.Usize)
  (z : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) z c
    let l ← lam.Lam.of WordInst a n
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1))

/-- [seed_engine::lam::powers_on]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.powers_on_loop
  {W : Type} (WordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (n : Std.Usize) (z : alloc.vec.Vec (Array W 256#usize))
  (out : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1) => lam.powers_on_loop.body WordInst n z iter1 out1)
    (iter, out)

/-- [seed_engine::lam::powers_on]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.powers_on
  {W : Type} (WordInst : lam.Word W) (e : small.Small) (n : Std.Usize) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  let z ← lam.powers WordInst e n
  let out := alloc.vec.Vec.with_capacity lam.Lam e.m
  lam.powers_on_loop WordInst { start := 0#usize, «end» := e.m } n z out

/-- [seed_engine::lam::{seed_engine::lam::Lam}::plus]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.plus
  (self : lam.Lam) (b : lam.Lam) (n : Std.Usize) : Result lam.Lam := do
  let a ← lam.plus U64.Insts.Seed_engineLamWord self b
  lam.Lam.of U64.Insts.Seed_engineLamWord a n

/-- [seed_engine::lam::{seed_engine::lam::Lam}::minus]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.minus
  (self : lam.Lam) (b : lam.Lam) (n : Std.Usize) : Result lam.Lam := do
  let a ← lam.minus U64.Insts.Seed_engineLamWord self b
  lam.Lam.of U64.Insts.Seed_engineLamWord a n

/-- [seed_engine::lam::{seed_engine::lam::Lam}::times]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.times
  (self : lam.Lam) (b : lam.Lam) (n : Std.Usize) : Result lam.Lam := do
  if n <= 32#usize
  then
    let s ← lift (Array.to_slice self)
    let a ← lam.read U32.Insts.Seed_engineLamWord s
    let s1 ← lift (Array.to_slice b)
    let a1 ← lam.read U32.Insts.Seed_engineLamWord s1
    let a2 ← lam.times U32.Insts.Seed_engineLamWord a a1
    lam.Lam.of U32.Insts.Seed_engineLamWord a2 n
  else
    let a ← lam.times U64.Insts.Seed_engineLamWord self b
    lam.Lam.of U64.Insts.Seed_engineLamWord a n

/-- [seed_engine::lam::{seed_engine::lam::Lam}::draw]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.draw
  (s : mldsa.keccak.Stream) (n : Std.Usize) :
  Result (lam.Lam × mldsa.keccak.Stream)
  := do
  let i ← 32#usize * n
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let bytes1 := deref_mut_back s3
  let s4 := alloc.vec.Vec.deref bytes1
  let r ← wire.take_wide s4 256#usize n
  match r with
  | core.result.Result.Ok values =>
    let a := lam.Lam.ZERO
    let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let s6 := alloc.vec.Vec.deref values
    let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s5 s6
    let a1 := to_slice_mut_back s7
    ok (a1, s2)
  | core.result.Result.Err _ => ok (lam.Lam.ZERO, s2)

/-- [seed_engine::lam::{seed_engine::lam::Lam}::powers]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.powers
  (e : small.Small) (n : Std.Usize) : Result (alloc.vec.Vec lam.Lam) := do
  if n <= 32#usize
  then lam.powers_on U32.Insts.Seed_engineLamWord e n
  else lam.powers_on U64.Insts.Seed_engineLamWord e n

/-- [seed_engine::lam::{seed_engine::lam::Lam}::basis]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.basis_loop.body
  (z : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c - 1#usize
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) out i
    let s ← lift (Array.to_slice l)
    let a ← lam.read U32.Insts.Seed_engineLamWord s
    let a1 ← lam.times U32.Insts.Seed_engineLamWord a z
    let l1 ← lam.Lam.of U32.Insts.Seed_engineLamWord a1 32#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        out c
    let out1 := index_mut_back l1
    ok (cont (iter1, out1))

/-- [seed_engine::lam::{seed_engine::lam::Lam}::basis]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.basis_loop
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.U32 256#usize)
  (out : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1) => lam.Lam.basis_loop.body z iter1 out1)
    (iter, out)

/-- [seed_engine::lam::{seed_engine::lam::Lam}::basis]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.basis (e : small.Small) : Result (alloc.vec.Vec lam.Lam) := do
  let i ← core.num.Usize.trailing_zeros e.m
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 - 1#usize
  let z ← Array.index_usize lam.roots.ROOTS i2
  let out ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO e.m
  let l ← lam.Lam.of U32.Insts.Seed_engineLamWord z 32#usize
  let (l1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam) out
      0#usize
  let a ← Array.update l1 0#usize 1#u64
  let out1 := index_mut_back a
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam)
      out1 1#usize
  let out2 := index_mut_back1 l
  lam.Lam.basis_loop { start := 2#usize, «end» := e.m } z out2

/-- [seed_engine::lam::{seed_engine::lam::Lam}::embed]: loop body 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.embed_loop.body
  (z : Slice lam.Lam) (a : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let l ← Slice.index_usize z c
    let i ← Array.index_usize a c
    let s1 ← lam.add_scaled U64.Insts.Seed_engineLamWord s l i
    let out1 := to_slice_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::lam::{seed_engine::lam::Lam}::embed]: loop 0:
    Source: 'seed-engine/src/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.embed_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice lam.Lam)
  (a : Array Std.U64 8#usize) (out : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, out1) => lam.Lam.embed_loop.body z a iter1 out1)
    (iter, out)

/-- [seed_engine::lam::{seed_engine::lam::Lam}::embed]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.embed
  (z : Slice lam.Lam) (a : Array Std.U64 8#usize) (n : Std.Usize) :
  Result lam.Lam
  := do
  let out ← lam.zero U64.Insts.Seed_engineLamWord
  let i := Slice.len z
  let out1 ← lam.Lam.embed_loop { start := 0#usize, «end» := i } z a out
  lam.Lam.of U64.Insts.Seed_engineLamWord out1 n

/-- [seed_engine::lam::{seed_engine::lam::Lam}::pack]:
    Source: 'seed-engine/src/lam.rs' -/
def _root_.seed_engine.lam.Lam.pack
  (z : Slice lam.Lam) (planes : Slice Std.U64) (count : Std.Usize)
  («at» : Std.Usize) (n : Std.Usize) :
  Result lam.Lam
  := do
  if n <= 32#usize
  then lam.pack_on U32.Insts.Seed_engineLamWord z planes count «at» n
  else lam.pack_on U64.Insts.Seed_engineLamWord z planes count «at» n

end seed_engine
