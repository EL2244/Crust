-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::extension::{impl core::clone::Clone for gyre_helped::extension::Ext<D>}::clone]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.Insts.CoreCloneClone.clone
  {D : Std.Usize} (self : extension.Ext D) : Result (extension.Ext D) := do
  ok self

/-- Trait implementation: [gyre_helped::extension::{impl core::clone::Clone for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.Insts.CoreCloneClone (D : Std.Usize) : core.clone.Clone
  (extension.Ext D) := {
  clone := extension.Ext.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::extension::{impl core::marker::Copy for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.Insts.CoreMarkerCopy (D : Std.Usize) : core.marker.Copy
  (extension.Ext D) := {
  cloneInst := extension.Ext.Insts.CoreCloneClone D
}

/-- [gyre_helped::extension::{impl core::default::Default for gyre_helped::extension::Ext<D>}::default]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.Insts.CoreDefaultDefault.default
  (D : Std.Usize) : Result (extension.Ext D) := do
  let a := Array.repeat D 0#u32
  ok a

/-- Trait implementation: [gyre_helped::extension::{impl core::default::Default for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.Insts.CoreDefaultDefault (D : Std.Usize) :
  core.default.Default (extension.Ext D) := {
  default := extension.Ext.Insts.CoreDefaultDefault.default D
}

/-- Trait implementation: [gyre_helped::extension::{impl zeroize::DefaultIsZeroes for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.Insts.ZeroizeDefaultIsZeroes (D : Std.Usize) :
  zeroize.DefaultIsZeroes (extension.Ext D) := {
  coremarkerCopyInst := extension.Ext.Insts.CoreMarkerCopy D
  coredefaultDefaultInst := extension.Ext.Insts.CoreDefaultDefault D
}

/-- [gyre_helped::extension::tail]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.tail (d : Std.Usize) : Result Std.U32 := do
  match d.val with
  | 6 => ok 7#u32
  | 8 => ok 5#u32
  | 11 => ok 2#u32
  | 12 => ok 7#u32
  | 16 => ok 5#u32
  | _ => ok 0#u32

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::ZERO]
    Source: 'gyre-helped/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.extension.Ext.ZERO (D : Std.Usize) : extension.Ext D :=
  let a := Array.repeat D 0#u32
  a

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::at]: loop body 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.at_loop.body
  {D : Std.Usize} (values : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32 D))
    (Array Std.U32 D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize values i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::at]: loop 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.at_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) («at» : Std.Usize) (out : Array Std.U32 D) :
  Result (Array Std.U32 D)
  := do
  loop
    (fun (iter1, out1) => extension.Ext.at_loop.body values «at» iter1 out1)
    (iter, out)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::at]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.at
  (D : Std.Usize) (values : Slice Std.U32) («at» : Std.Usize) :
  Result (extension.Ext D)
  := do
  let out := Array.repeat D 0#u32
  let out1 ←
    extension.Ext.at_loop { start := 0#usize, «end» := D } values «at» out
  ok out1

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::plus]: loop body 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.plus_loop.body
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (b : extension.Ext D)
  (out : Array Std.U32 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext D) ×
    (Array Std.U32 D)) (Array Std.U32 D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← Array.index_usize b i
    let i3 ← mldsa.ring.add i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, b, a))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::plus]: loop 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.plus_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (b : extension.Ext D)
  (out : Array Std.U32 D) :
  Result (Array Std.U32 D)
  := do
  loop
    (fun (iter1, b1, out1) => extension.Ext.plus_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::plus]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.plus
  {D : Std.Usize} (self : extension.Ext D) (b : extension.Ext D) :
  Result (extension.Ext D)
  := do
  let out ← extension.Ext.plus_loop { start := 0#usize, «end» := D } b self
  ok out

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::minus]: loop body 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.minus_loop.body
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (b : extension.Ext D)
  (out : Array Std.U32 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext D) ×
    (Array Std.U32 D)) (Array Std.U32 D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← Array.index_usize b i
    let i3 ← mldsa.ring.sub i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, b, a))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::minus]: loop 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.minus_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (b : extension.Ext D)
  (out : Array Std.U32 D) :
  Result (Array Std.U32 D)
  := do
  loop
    (fun (iter1, b1, out1) => extension.Ext.minus_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::minus]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.minus
  {D : Std.Usize} (self : extension.Ext D) (b : extension.Ext D) :
  Result (extension.Ext D)
  := do
  let out ← extension.Ext.minus_loop { start := 0#usize, «end» := D } b self
  ok out

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::scale]: loop body 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.scale_loop.body
  {D : Std.Usize} (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32 D))
    (Array Std.U32 D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← mldsa.ring.mul i1 x
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::scale]: loop 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.scale_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : Std.U32)
  (out : Array Std.U32 D) :
  Result (Array Std.U32 D)
  := do
  loop
    (fun (iter1, out1) => extension.Ext.scale_loop.body x iter1 out1)
    (iter, out)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::scale]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.scale
  {D : Std.Usize} (self : extension.Ext D) (x : Std.U32) :
  Result (extension.Ext D)
  := do
  let out ← extension.Ext.scale_loop { start := 0#usize, «end» := D } x self
  ok out

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::times]: loop body 1:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.times_loop0_loop0.body
  {D : Std.Usize} (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext D) (b : extension.Ext D)
  (wide : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext D) ×
    (extension.Ext D) × (Array Std.U64 32#usize)) ((extension.Ext D) ×
    (extension.Ext D) × (Array Std.U64 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, b, wide))
  | some j =>
    let i1 ← Array.index_usize self i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Array.index_usize b j
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i2 * i4
    let i6 ← i + j
    let i7 ← Array.index_usize wide i6
    let i8 ← i7 + i5
    let a ← Array.update wide i6 i8
    ok (cont (iter1, self, b, a))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::times]: loop 1:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.times_loop0_loop0
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext D) (b : extension.Ext D)
  (wide : Array Std.U64 32#usize) (i : Std.Usize) :
  Result ((extension.Ext D) × (extension.Ext D) × (Array Std.U64 32#usize))
  := do
  loop
    (fun (iter1, self1, b1, wide1) => extension.Ext.times_loop0_loop0.body i
      iter1 self1 b1 wide1)
    (iter, self, b, wide)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::times]: loop body 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.times_loop0.body
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext D) (b : extension.Ext D)
  (wide : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext D) ×
    (extension.Ext D) × (Array Std.U64 32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let (self1, b1, wide1) ←
      extension.Ext.times_loop0_loop0 { start := 0#usize, «end» := D } self b
        wide i
    ok (cont (iter1, self1, b1, wide1))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::times]: loop 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.times_loop0
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext D) (b : extension.Ext D)
  (wide : Array Std.U64 32#usize) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, self1, b1, wide1) => extension.Ext.times_loop0.body iter1
      self1 b1 wide1)
    (iter, self, b, wide)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::times]: loop body 2:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.times_loop1.body
  {D : Std.Usize} (wide : Array Std.U64 32#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32 D))
    (Array Std.U32 D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i + D
    let i2 ← Array.index_usize wide i1
    let high ← mldsa.ring.reduce i2
    let i3 ← Array.index_usize wide i
    let i4 ← mldsa.ring.reduce i3
    let i5 ← extension.tail D
    let i6 ← mldsa.ring.mul high i5
    let i7 ← mldsa.ring.add i4 i6
    let a ← Array.update out i i7
    ok (cont (iter1, a))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::times]: loop 2:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.times_loop1
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (wide : Array Std.U64 32#usize) (out : Array Std.U32 D) :
  Result (Array Std.U32 D)
  := do
  loop
    (fun (iter1, out1) => extension.Ext.times_loop1.body wide iter1 out1)
    (iter, out)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::times]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.times
  {D : Std.Usize} (self : extension.Ext D) (b : extension.Ext D) :
  Result (extension.Ext D)
  := do
  let wide := Array.repeat 32#usize 0#u64
  let wide1 ←
    extension.Ext.times_loop0 { start := 0#usize, «end» := D } self b wide
  let out := Array.repeat D 0#u32
  let out1 ←
    extension.Ext.times_loop1 { start := 0#usize, «end» := D } wide1 out
  ok out1

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::plus_product]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.plus_product
  {D : Std.Usize} (self : extension.Ext D) (a : extension.Ext D)
  (b : extension.Ext D) :
  Result (extension.Ext D)
  := do
  let e ← extension.Ext.times a b
  extension.Ext.plus self e

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::plus_scaled]: loop body 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.plus_scaled_loop.body
  {D : Std.Usize} (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : extension.Ext D) (out : Array Std.U32 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext D) ×
    (Array Std.U32 D)) (Array Std.U32 D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← Array.index_usize a i
    let i3 ← mldsa.ring.mul i2 x
    let i4 ← mldsa.ring.add i1 i3
    let a1 ← Array.update out i i4
    ok (cont (iter1, a, a1))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::plus_scaled]: loop 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.plus_scaled_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (a : extension.Ext D)
  (x : Std.U32) (out : Array Std.U32 D) :
  Result (Array Std.U32 D)
  := do
  loop
    (fun (iter1, a1, out1) => extension.Ext.plus_scaled_loop.body x iter1 a1
      out1)
    (iter, a, out)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::plus_scaled]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.plus_scaled
  {D : Std.Usize} (self : extension.Ext D) (a : extension.Ext D) (x : Std.U32)
  :
  Result (extension.Ext D)
  := do
  let out ←
    extension.Ext.plus_scaled_loop { start := 0#usize, «end» := D } a x self
  ok out

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::push_to]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.push_to
  {D : Std.Usize} (self : extension.Ext D) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice self)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s

end gyre_helped
