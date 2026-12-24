-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::small::{seed_engine::small::Small}::of]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.of (n : Std.Usize) : Result small.Small := do
  if n < 4#usize
  then ok { m := 2#usize, low := 3#u8 }
  else
    if n < 16#usize
    then ok { m := 4#usize, low := 3#u8 }
    else ok { m := 8#usize, low := 27#u8 }

/-- [seed_engine::small::{impl core::clone::Clone for seed_engine::small::Small}::clone]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.Insts.CoreCloneClone.clone
  (self : small.Small) : Result small.Small := do
  ok self

/-- Trait implementation: [seed_engine::small::{impl core::clone::Clone for seed_engine::small::Small}]
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
def _root_.seed_engine.small.Small.Insts.CoreCloneClone : core.clone.Clone small.Small := {
  clone := small.Small.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::small::{impl core::marker::Copy for seed_engine::small::Small}]
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
def _root_.seed_engine.small.Small.Insts.CoreMarkerCopy : core.marker.Copy small.Small := {
  cloneInst := small.Small.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::small::{impl core::marker::StructuralPartialEq for seed_engine::small::Small}]
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
def _root_.seed_engine.small.Small.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq small.Small := {
}

/-- [seed_engine::small::{impl core::cmp::PartialEq<seed_engine::small::Small> for seed_engine::small::Small}::eq]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.Insts.CoreCmpPartialEqSmall.eq
  (self : small.Small) (other : small.Small) : Result Bool := do
  if self.low = other.low
  then ok (self.m = other.m)
  else ok false

/-- Trait implementation: [seed_engine::small::{impl core::cmp::PartialEq<seed_engine::small::Small> for seed_engine::small::Small}]
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
impl_def small.Small.Insts.CoreCmpPartialEqSmall : core.cmp.PartialEq
  small.Small small.Small := {
  eq := small.Small.Insts.CoreCmpPartialEqSmall.eq
  ne := core.cmp.PartialEq.ne.trait_default
    small.Small.Insts.CoreCmpPartialEqSmall
}

/-- [seed_engine::small::{impl core::cmp::Eq for seed_engine::small::Small}::assert_fields_are_eq]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.Insts.CoreCmpEq.assert_fields_are_eq
  (self : small.Small) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::small::{impl core::cmp::Eq for seed_engine::small::Small}]
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
def _root_.seed_engine.small.Small.Insts.CoreCmpEq : core.cmp.Eq small.Small := {
  partialEqInst := small.Small.Insts.CoreCmpPartialEqSmall
  assert_fields_are_eq := small.Small.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::small::{seed_engine::small::Small}::double]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.double (self : small.Small) (a : Std.U8) : Result Std.U8 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← i <<< 1#i32
  let i2 ← 1#u32 <<< self.m
  let i3 ← i2 - 1#u32
  let i4 ← lift (i1 &&& i3)
  let shifted ← lift (UScalar.cast .U8 i4)
  let i5 ← self.m - 1#usize
  let i6 ← a >>> i5
  let i7 ← lift (i6 &&& 1#u8)
  if i7 = 1#u8
  then ok (shifted ^^^ self.low)
  else ok shifted

/-- [seed_engine::small::{seed_engine::small::Small}::mul]: loop body 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop_body]
def _root_.seed_engine.small.Small.mul_loop.body
  (i : Std.Usize) (i1 : Std.U8) (b : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) (a : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i2 ← b >>> c
    let i3 ← lift (i2 &&& 1#u8)
    let out1 ← if i3 = 1#u8
               then ok (out ^^^ a)
               else ok out
    let a1 ← small.Small.double { m := i, low := i1 } a
    ok (cont (iter1, out1, a1))

/-- [seed_engine::small::{seed_engine::small::Small}::mul]: loop 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop]
def _root_.seed_engine.small.Small.mul_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (b : Std.U8) (out : Std.U8) (a : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1, a1) => small.Small.mul_loop.body i i1 b iter1 out1 a1)
    (iter, out, a)

/-- [seed_engine::small::{seed_engine::small::Small}::mul]:
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
def _root_.seed_engine.small.Small.mul
  (self : small.Small) (a : Std.U8) (b : Std.U8) : Result Std.U8 := do
  small.Small.mul_loop { start := 0#usize, «end» := self.m } self.m self.low b
    0#u8 a

/-- [seed_engine::small::{seed_engine::small::Small}::inverse]: loop body 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop_body]
def _root_.seed_engine.small.Small.inverse_loop.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U8) (square : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let square1 ← small.Small.mul { m := i, low := i1 } square square
    let out1 ← small.Small.mul { m := i, low := i1 } out square1
    ok (cont (iter1, out1, square1))

/-- [seed_engine::small::{seed_engine::small::Small}::inverse]: loop 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop]
def _root_.seed_engine.small.Small.inverse_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (out : Std.U8) (square : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1, square1) => small.Small.inverse_loop.body i i1 iter1
      out1 square1)
    (iter, out, square)

/-- [seed_engine::small::{seed_engine::small::Small}::inverse]:
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
def _root_.seed_engine.small.Small.inverse (self : small.Small) (a : Std.U8) : Result Std.U8 := do
  small.Small.inverse_loop { start := 1#usize, «end» := self.m } self.m
    self.low 1#u8 a

/-- [seed_engine::small::{seed_engine::small::Small}::phi_at]: loop body 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop_body]
def _root_.seed_engine.small.Small.phi_at_loop.body
  (self : small.Small) (set : Std.U32) (j : Std.Usize) (a : Std.U8)
  (iter : core.ops.range.Range Std.I32) (above : Std.U8) (below : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U8 × Std.U8)
    (Std.U8 × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (above, below))
  | some u =>
    let i ← set >>> u
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← lift (IScalar.hcast .U8 u)
      let i3 ← i2 + 1#u8
      let i4 ← lift (UScalar.cast .U8 j)
      let i5 ← i4 + 1#u8
      let i6 ← lift (i3 ^^^ i5)
      let above1 ← small.Small.mul self above i6
      let i7 ← lift (IScalar.hcast .U8 u)
      let i8 ← i7 + 1#u8
      let i9 ← lift (i8 ^^^ a)
      let below1 ← small.Small.mul self below i9
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [seed_engine::small::{seed_engine::small::Small}::phi_at]: loop 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop]
def _root_.seed_engine.small.Small.phi_at_loop
  (iter : core.ops.range.Range Std.I32) (self : small.Small) (set : Std.U32)
  (j : Std.Usize) (a : Std.U8) (above : Std.U8) (below : Std.U8) :
  Result (Std.U8 × Std.U8)
  := do
  loop
    (fun (iter1, above1, below1) => small.Small.phi_at_loop.body self set j a
      iter1 above1 below1)
    (iter, above, below)

/-- [seed_engine::small::{seed_engine::small::Small}::phi_at]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.phi_at
  (self : small.Small) (set : Std.U32) (j : Std.Usize) (a : Std.U8) :
  Result Std.U8
  := do
  let (above, below) ←
    small.Small.phi_at_loop { start := 0#i32, «end» := 32#i32 } self set j a
      1#u8 1#u8
  let i ← small.Small.inverse self below
  small.Small.mul self above i

/-- [seed_engine::small::{seed_engine::small::Small}::lagrange_at]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.lagrange_at
  (self : small.Small) (panel : Std.U32) (j : Std.Usize) (a : Std.U8) :
  Result Std.U8
  := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let i3 ← small.Small.phi_at self i2 j a
  small.Small.inverse self i3

/-- [seed_engine::small::{seed_engine::small::Small}::lagrange]:
    Source: 'seed-engine/src/small.rs' -/
def _root_.seed_engine.small.Small.lagrange
  (self : small.Small) (panel : Std.U32) (j : Std.Usize) : Result Std.U8 := do
  small.Small.lagrange_at self panel j 0#u8

/-- [seed_engine::small::{seed_engine::small::Small}::add_scaled]: loop body 2:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop_body]
def _root_.seed_engine.small.Small.add_scaled_loop0_loop0_loop0.body
  («from» : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize «from» i
    let i2 ← Slice.index_usize into i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update into i i3
    ok (cont (iter1, s))

/-- [seed_engine::small::{seed_engine::small::Small}::add_scaled]: loop 2:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop]
def _root_.seed_engine.small.Small.add_scaled_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  («from» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => small.Small.add_scaled_loop0_loop0_loop0.body «from»
      iter1 into1)
    (iter, into)

/-- [seed_engine::small::{seed_engine::small::Small}::add_scaled]: loop body 1:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop_body]
def _root_.seed_engine.small.Small.add_scaled_loop0_loop0.body
  (x : Slice Std.U64) (w : Std.Usize) (column : Std.U8) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i ← column >>> d
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let i2 ← d * w
      let i3 ← d + 1#usize
      let i4 ← i3 * w
      let (into, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
          { start := i2, «end» := i4 }
      let i5 ← c * w
      let i6 ← c + 1#usize
      let i7 ← i6 * w
      let «from» ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) x
          { start := i5, «end» := i7 }
      let into1 ←
        small.Small.add_scaled_loop0_loop0_loop0
          { start := 0#usize, «end» := w } into «from»
      let out1 := index_mut_back into1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::small::{seed_engine::small::Small}::add_scaled]: loop 1:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop]
def _root_.seed_engine.small.Small.add_scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (w : Std.Usize) (column : Std.U8) (c : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => small.Small.add_scaled_loop0_loop0.body x w column c
      iter1 out1)
    (iter, out)

/-- [seed_engine::small::{seed_engine::small::Small}::add_scaled]: loop body 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop_body]
def _root_.seed_engine.small.Small.add_scaled_loop0.body
  (i : Std.Usize) (i1 : Std.U8) (x : Slice Std.U64) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (column : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.U8) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      small.Small.add_scaled_loop0_loop0 { start := 0#usize, «end» := i } out x
        w column c
    let column1 ← small.Small.double { m := i, low := i1 } column
    ok (cont (iter1, out1, column1))

/-- [seed_engine::small::{seed_engine::small::Small}::add_scaled]: loop 0:
    Source: 'seed-engine/src/small.rs' -/
@[rust_loop]
def _root_.seed_engine.small.Small.add_scaled_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (out : Slice Std.U64) (x : Slice Std.U64) (w : Std.Usize) (column : Std.U8) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1, column1) => small.Small.add_scaled_loop0.body i i1 x w
      iter1 out1 column1)
    (iter, out, column)

/-- [seed_engine::small::{seed_engine::small::Small}::add_scaled]:
    Source: 'seed-engine/src/small.rs' -/
@[reducible]
def _root_.seed_engine.small.Small.add_scaled
  (self : small.Small) (out : Slice Std.U64) (x : Slice Std.U64)
  (w : Std.Usize) (a : Std.U8) :
  Result (Slice Std.U64)
  := do
  small.Small.add_scaled_loop0 { start := 0#usize, «end» := self.m } 
    self.m self.low out x w a

end seed_engine
