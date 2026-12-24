-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngine.Types
import Rust.LargeEngine.Ext
import Rust.LargeEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : Ext]

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Ring}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.Insts.CoreCloneClone.clone
  (self : base.Ring) : Result base.Ring := do
  ok self

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Ring}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Ring.Insts.CoreCloneClone : core.clone.Clone base.Ring := {
  clone := base.Ring.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::Copy for large_engine::base::Ring}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Ring.Insts.CoreMarkerCopy : core.marker.Copy base.Ring := {
  cloneInst := base.Ring.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::StructuralPartialEq for large_engine::base::Ring}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Ring.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq base.Ring := {
}

/-- [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Ring> for large_engine::base::Ring}::eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.Insts.CoreCmpPartialEqRing.eq
  (self : base.Ring) (other : base.Ring) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Ring> for large_engine::base::Ring}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
impl_def base.Ring.Insts.CoreCmpPartialEqRing : core.cmp.PartialEq base.Ring
  base.Ring := {
  eq := base.Ring.Insts.CoreCmpPartialEqRing.eq
  ne := core.cmp.PartialEq.ne.trait_default
    base.Ring.Insts.CoreCmpPartialEqRing
}

/-- [large_engine::base::{impl core::cmp::Eq for large_engine::base::Ring}::assert_fields_are_eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.Insts.CoreCmpEq.assert_fields_are_eq
  (self : base.Ring) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::base::{impl core::cmp::Eq for large_engine::base::Ring}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Ring.Insts.CoreCmpEq : core.cmp.Eq base.Ring := {
  partialEqInst := base.Ring.Insts.CoreCmpPartialEqRing
  assert_fields_are_eq := base.Ring.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::base::RINGS]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.RINGS : Array base.Ring 4#usize :=
  Array.make 4#usize [
    base.Ring.Bit, base.Ring.Small, base.Ring.Wide, base.Ring.Q
    ]

/-- [large_engine::base::{large_engine::base::Ring}::bits]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.bits (self : base.Ring) : Result Std.Usize := do
  let self1 := read_discriminant self
  let i ← lift (IScalar.hcast .Usize self1)
  Array.index_usize
    (Array.make 5#usize [ 1#usize, 17#usize, 64#usize, 23#usize, 104#usize ]) i

/-- [large_engine::base::{large_engine::base::Ring}::planes]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.planes (self : base.Ring) : Result Std.Usize := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq self base.Ring.Q
  if b
  then ok 1#usize
  else ok 8#usize

/-- [large_engine::base::{large_engine::base::Ring}::lanes]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.lanes (self : base.Ring) : Result Std.Usize := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq self base.Ring.Q
  if b
  then ok 1#usize
  else ok 4#usize

/-- [large_engine::base::{large_engine::base::Ring}::wider]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.wider (self : base.Ring) : Result (Option base.Ring) := do
  let self1 := read_discriminant self
  let i ← lift (IScalar.hcast .Usize self1)
  Array.index_usize
    (Array.make 5#usize [
      none, some base.Ring.Wide, some base.Ring.Huge, none, none
      ]) i

/-- [large_engine::base::{large_engine::base::Ring}::degree]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.degree (self : base.Ring) : Result Std.Usize := do
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq self base.Ring.Q
  if b
  then ok seed_engine.fq.DEGREE
  else ok 256#usize

/-- [large_engine::base::{large_engine::base::Ring}::bytes]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Ring.bytes
  (planes : Std.Usize) (count : Std.Usize) (bits : Std.Usize) :
  Result Std.Usize
  := do
  let i ← seed_engine.wire.bytes count bits
  planes * i

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Bit}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.CoreCloneClone.clone
  (self : base.Bit) : Result base.Bit := do
  ok self

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Bit}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.CoreCloneClone : core.clone.Clone base.Bit := {
  clone := base.Bit.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::Copy for large_engine::base::Bit}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.CoreMarkerCopy : core.marker.Copy base.Bit := {
  cloneInst := base.Bit.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::StructuralPartialEq for large_engine::base::Bit}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq base.Bit := {
}

/-- [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Bit> for large_engine::base::Bit}::eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.CoreCmpPartialEqBit.eq
  (self : base.Bit) (other : base.Bit) : Result Bool := do
  ok true

/-- Trait implementation: [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Bit> for large_engine::base::Bit}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
impl_def base.Bit.Insts.CoreCmpPartialEqBit : core.cmp.PartialEq base.Bit
  base.Bit := {
  eq := base.Bit.Insts.CoreCmpPartialEqBit.eq
  ne := core.cmp.PartialEq.ne.trait_default base.Bit.Insts.CoreCmpPartialEqBit
}

/-- [large_engine::base::{impl core::cmp::Eq for large_engine::base::Bit}::assert_fields_are_eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.CoreCmpEq.assert_fields_are_eq
  (self : base.Bit) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::base::{impl core::cmp::Eq for large_engine::base::Bit}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.CoreCmpEq : core.cmp.Eq base.Bit := {
  partialEqInst := base.Bit.Insts.CoreCmpPartialEqBit
  assert_fields_are_eq := base.Bit.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Small}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.CoreCloneClone.clone
  (self : base.Small) : Result base.Small := do
  ok self

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Small}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.CoreCloneClone : core.clone.Clone base.Small := {
  clone := base.Small.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::Copy for large_engine::base::Small}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.CoreMarkerCopy : core.marker.Copy base.Small := {
  cloneInst := base.Small.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::StructuralPartialEq for large_engine::base::Small}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq base.Small := {
}

/-- [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Small> for large_engine::base::Small}::eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.CoreCmpPartialEqSmall.eq
  (self : base.Small) (other : base.Small) : Result Bool := do
  ok true

/-- Trait implementation: [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Small> for large_engine::base::Small}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
impl_def base.Small.Insts.CoreCmpPartialEqSmall : core.cmp.PartialEq base.Small
  base.Small := {
  eq := base.Small.Insts.CoreCmpPartialEqSmall.eq
  ne := core.cmp.PartialEq.ne.trait_default
    base.Small.Insts.CoreCmpPartialEqSmall
}

/-- [large_engine::base::{impl core::cmp::Eq for large_engine::base::Small}::assert_fields_are_eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.CoreCmpEq.assert_fields_are_eq
  (self : base.Small) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::base::{impl core::cmp::Eq for large_engine::base::Small}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.CoreCmpEq : core.cmp.Eq base.Small := {
  partialEqInst := base.Small.Insts.CoreCmpPartialEqSmall
  assert_fields_are_eq := base.Small.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Wide}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.CoreCloneClone.clone
  (self : base.Wide) : Result base.Wide := do
  ok self

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Wide}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.CoreCloneClone : core.clone.Clone base.Wide := {
  clone := base.Wide.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::Copy for large_engine::base::Wide}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.CoreMarkerCopy : core.marker.Copy base.Wide := {
  cloneInst := base.Wide.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::StructuralPartialEq for large_engine::base::Wide}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq base.Wide := {
}

/-- [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Wide> for large_engine::base::Wide}::eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.CoreCmpPartialEqWide.eq
  (self : base.Wide) (other : base.Wide) : Result Bool := do
  ok true

/-- Trait implementation: [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Wide> for large_engine::base::Wide}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
impl_def base.Wide.Insts.CoreCmpPartialEqWide : core.cmp.PartialEq base.Wide
  base.Wide := {
  eq := base.Wide.Insts.CoreCmpPartialEqWide.eq
  ne := core.cmp.PartialEq.ne.trait_default
    base.Wide.Insts.CoreCmpPartialEqWide
}

/-- [large_engine::base::{impl core::cmp::Eq for large_engine::base::Wide}::assert_fields_are_eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.CoreCmpEq.assert_fields_are_eq
  (self : base.Wide) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::base::{impl core::cmp::Eq for large_engine::base::Wide}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.CoreCmpEq : core.cmp.Eq base.Wide := {
  partialEqInst := base.Wide.Insts.CoreCmpPartialEqWide
  assert_fields_are_eq := base.Wide.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Q}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.CoreCloneClone.clone (self : base.Q) : Result base.Q := do
  ok self

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Q}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.CoreCloneClone : core.clone.Clone base.Q := {
  clone := base.Q.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::Copy for large_engine::base::Q}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.CoreMarkerCopy : core.marker.Copy base.Q := {
  cloneInst := base.Q.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::StructuralPartialEq for large_engine::base::Q}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq base.Q := {
}

/-- [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Q> for large_engine::base::Q}::eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.CoreCmpPartialEqQ.eq
  (self : base.Q) (other : base.Q) : Result Bool := do
  ok true

/-- Trait implementation: [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Q> for large_engine::base::Q}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
impl_def base.Q.Insts.CoreCmpPartialEqQ : core.cmp.PartialEq base.Q base.Q := {
  eq := base.Q.Insts.CoreCmpPartialEqQ.eq
  ne := core.cmp.PartialEq.ne.trait_default base.Q.Insts.CoreCmpPartialEqQ
}

/-- [large_engine::base::{impl core::cmp::Eq for large_engine::base::Q}::assert_fields_are_eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.CoreCmpEq.assert_fields_are_eq
  (self : base.Q) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::base::{impl core::cmp::Eq for large_engine::base::Q}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.CoreCmpEq : core.cmp.Eq base.Q := {
  partialEqInst := base.Q.Insts.CoreCmpPartialEqQ
  assert_fields_are_eq := base.Q.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Huge}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.CoreCloneClone.clone
  (self : base.Huge) : Result base.Huge := do
  ok self

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Huge}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge.Insts.CoreCloneClone : core.clone.Clone base.Huge := {
  clone := base.Huge.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::Copy for large_engine::base::Huge}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge.Insts.CoreMarkerCopy : core.marker.Copy base.Huge := {
  cloneInst := base.Huge.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::StructuralPartialEq for large_engine::base::Huge}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq base.Huge := {
}

/-- [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Huge> for large_engine::base::Huge}::eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.CoreCmpPartialEqHuge.eq
  (self : base.Huge) (other : base.Huge) : Result Bool := do
  ok true

/-- Trait implementation: [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Huge> for large_engine::base::Huge}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
impl_def base.Huge.Insts.CoreCmpPartialEqHuge : core.cmp.PartialEq base.Huge
  base.Huge := {
  eq := base.Huge.Insts.CoreCmpPartialEqHuge.eq
  ne := core.cmp.PartialEq.ne.trait_default
    base.Huge.Insts.CoreCmpPartialEqHuge
}

/-- [large_engine::base::{impl core::cmp::Eq for large_engine::base::Huge}::assert_fields_are_eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.CoreCmpEq.assert_fields_are_eq
  (self : base.Huge) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::base::{impl core::cmp::Eq for large_engine::base::Huge}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge.Insts.CoreCmpEq : core.cmp.Eq base.Huge := {
  partialEqInst := base.Huge.Insts.CoreCmpPartialEqHuge
  assert_fields_are_eq := base.Huge.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::base::mask]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.mask (bits : Std.Usize) : Result Std.U64 := do
  let i ← 64#usize - bits
  core.num.U64.MAX >>> i

/-- [large_engine::base::odd_inverse]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.odd_inverse_loop.body
  (a : Std.U64) (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let i ← lift (core.num.U64.wrapping_mul a out)
    let i1 ← lift (core.num.U64.wrapping_sub 2#u64 i)
    let out1 ← lift (core.num.U64.wrapping_mul out i1)
    ok (cont (iter1, out1))

/-- [large_engine::base::odd_inverse]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.odd_inverse_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U64) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => base.odd_inverse_loop.body a iter1 out1)
    (iter, out)

/-- [large_engine::base::odd_inverse]:
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.odd_inverse (a : Std.U64) : Result Std.U64 := do
  base.odd_inverse_loop { start := 0#usize, «end» := 5#usize } a a

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_high
  (s : Slice Std.U64) (p : ((Slice Std.U64) × (Slice Std.U64)))
  (s1 : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_high
  (s : Slice Std.U32) (p : ((Slice Std.U64) × (Slice Std.U64)))
  (s1 : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_high
  (s : Slice Std.U64) (p : ((Slice Std.U64) × (Slice Std.U64)))
  (s1 : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_high
  (s : Slice Std.U32) (p : ((Slice Std.U64) × (Slice Std.U64)))
  (s1 : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.high
  (s : Slice Std.U64) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.high
  (s : Slice Std.U32) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.high
  (s : Slice Std.U64) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.high
  (s : Slice Std.U32) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::put_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.put_high
  (s : Slice Std.U64) (i : Std.Usize) (i1 : Std.U64) :
  Result (Slice Std.U64)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::put_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.put_high
  (s : Slice Std.U32) (i : Std.Usize) (i1 : Std.U64) :
  Result (Slice Std.U32)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::put_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.put_high
  (s : Slice Std.U64) (i : Std.Usize) (i1 : Std.U64) :
  Result (Slice Std.U64)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::put_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.put_high
  (s : Slice Std.U32) (i : Std.Usize) (i1 : Std.U64) :
  Result (Slice Std.U32)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::word]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.word
  (s : Slice Std.U32) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::word]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.word
  (s : Slice Std.U64) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::word]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.word
  (s : Slice Std.U128) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::word]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.word
  (s : Slice Std.U32) (i : Std.Usize) : Result Std.U64 := do
  ok 0#u64

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_bits]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_bits
  (s : Slice Std.U32) (i : Std.Usize) (s1 : Slice Std.U64) (i1 : Std.Usize)
  (i2 : Std.Usize) :
  Result (Slice Std.U32)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_bits]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_bits
  (s : Slice Std.U64) (i : Std.Usize) (s1 : Slice Std.U64) (i1 : Std.Usize)
  (i2 : Std.Usize) :
  Result (Slice Std.U64)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_bits]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_bits
  (s : Slice Std.U128) (i : Std.Usize) (s1 : Slice Std.U64) (i1 : Std.Usize)
  (i2 : Std.Usize) :
  Result (Slice Std.U128)
  := do
  ok s

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_bits]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_bits
  (s : Slice Std.U32) (i : Std.Usize) (s1 : Slice Std.U64) (i1 : Std.Usize)
  (i2 : Std.Usize) :
  Result (Slice Std.U32)
  := do
  ok s

/-- [large_engine::base::bit_rows]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.bit_rows_loop0_loop0.body
  (first : Std.U64) (second : Std.U64) (block : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) ((Array Std.U64 8#usize) × (Array
    Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some i =>
    let i1 ← Array.index_usize block i
    let i2 ← lift (i1 &&& first)
    let i3 ← Array.index_usize a i
    let i4 ← lift (i3 ^^^ i2)
    let a1 ← Array.update a i i4
    let i5 ← Array.index_usize block i
    let i6 ← lift (i5 &&& second)
    let i7 ← Array.index_usize b i
    let i8 ← lift (i7 ^^^ i6)
    let a2 ← Array.update b i i8
    ok (cont (iter1, a1, a2))

/-- [large_engine::base::bit_rows]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.bit_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) (first : Std.U64) (second : Std.U64)
  (block : Array Std.U64 8#usize) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.bit_rows_loop0_loop0.body first second block
      iter1 a1 b1)
    (iter, a, b)

/-- [large_engine::base::bit_rows]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.bit_rows_loop0.body
  (x : Slice (Array Std.U64 8#usize)) (upper : Slice Std.U64)
  (lower : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) ((Array Std.U64 8#usize) × (Array
    Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some c =>
    let i ← Slice.index_usize upper c
    let first ← core.num.U64.wrapping_neg i
    let i1 ← Slice.index_usize lower c
    let second ← core.num.U64.wrapping_neg i1
    let block ← Slice.index_usize x c
    let (a1, b1) ←
      base.bit_rows_loop0_loop0 { start := 0#usize, «end» := 8#usize } a b
        first second block
    ok (cont (iter1, a1, b1))

/-- [large_engine::base::bit_rows]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.bit_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize))
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (upper : Slice Std.U64) (lower : Slice Std.U64) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.bit_rows_loop0.body x upper lower iter1 a1 b1)
    (iter, a, b)

/-- [large_engine::base::bit_rows]: loop body 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.bit_rows_loop1.body
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Slice.index_usize out i
    let i3 ← lift (i2 ^^^ i1)
    let out1 ← Slice.update out i i3
    let i4 ← Array.index_usize b i
    let i5 ← 8#usize + i
    let i6 ← Slice.index_usize out1 i5
    let i7 ← lift (i6 ^^^ i4)
    let s ← Slice.update out1 i5 i7
    ok (cont (iter1, s))

/-- [large_engine::base::bit_rows]: loop 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.bit_rows_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => base.bit_rows_loop1.body a b iter1 out1)
    (iter, out)

/-- [large_engine::base::bit_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.bit_rows
  (out : Slice Std.U64) (upper : Slice Std.U64) (lower : Slice Std.U64)
  (x : Slice (Array Std.U64 8#usize)) :
  Result (Slice Std.U64)
  := do
  let a := Array.repeat 8#usize 0#u64
  let b := Array.repeat 8#usize 0#u64
  let i := Slice.len x
  let upper1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) upper { «end» := i }
  let i1 := Slice.len x
  let lower1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) lower { «end» := i1 }
  let i2 := Slice.len x
  let (a1, b1) ←
    base.bit_rows_loop0 { start := 0#usize, «end» := i2 } x a b upper1 lower1
  base.bit_rows_loop1 { start := 0#usize, «end» := 8#usize } out a1 b1

/-- [large_engine::base::words_of]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.words_of_loop.body
  (all : Slice (Array Std.U8 8#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize all i
    let i1 ← lift (core.num.U64.from_le_bytes a)
    let s ← Slice.update out i i1
    ok (cont (iter1, s))

/-- [large_engine::base::words_of]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.words_of_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (all : Slice (Array Std.U8 8#usize)) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => base.words_of_loop.body all iter1 out1)
    (iter, out)

/-- [large_engine::base::words_of]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.words_of
  (out : Slice Std.U64) (all : Slice (Array Std.U8 8#usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  base.words_of_loop { start := 0#usize, «end» := i } out all

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::decode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.decode
  (b : Slice Std.U8) (out : Slice Std.U64) (count : Std.Usize) (i : Std.Usize)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let r ← seed_engine.wire.take_bits b count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let out1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 out s
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) val
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::encode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.encode
  (out : alloc.vec.Vec Std.U8) (x : Slice Std.U64) (count : Std.Usize)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← seed_engine.wire.put_bits out x count
  let b ← core.num.Usize.is_multiple_of count 8#usize
  if b
  then ok out1
  else
    let i1 := alloc.vec.Vec.len out1
    let last ← i1 - 1#usize
    let i2 ← count % 8#usize
    let i3 ← base.mask i2
    let i4 ← lift (UScalar.cast .U8 i3)
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out1 last
    let i6 ← lift (i5 &&& i4)
    ok (index_mut_back i6)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::draw]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.draw
  (s : mldsa.keccak.Stream) (out : Slice Std.U64) (count : Std.Usize)
  (i : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U64))
  := do
  let i1 := Slice.len out
  let i2 ← 8#usize * i1
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let i3 ← core.num.Usize.div_ceil count 8#usize
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := i3 }
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let bytes1 := index_mut_back s3
  let s4 := alloc.vec.Vec.deref bytes1
  let (s5, _) ← core.slice.Slice.as_chunks 8#usize s4
  let out1 ← base.words_of out s5
  let b ← core.num.Usize.is_multiple_of count 64#usize
  let out2 ←
    if b
    then ok out1
    else
      do
      let i4 ← count % 64#usize
      let i5 ← base.mask i4
      let i6 ← count / 64#usize
      let i7 ← Slice.index_usize out1 i6
      let i8 ← lift (i7 &&& i5)
      Slice.update out1 i6 i8
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s2, out2)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::put]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.put
  (x : Slice Std.U64) (lane : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← lift (value &&& 1#u64)
  let i1 ← lane % 64#usize
  let i2 ← i <<< i1
  let i3 ← lane / 64#usize
  let i4 ← Slice.index_usize x i3
  let i5 ← lift (i4 ^^^ i2)
  Slice.update x i3 i5

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::get]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.get
  (x : Slice Std.U64) (lane : Std.Usize) : Result Std.U64 := do
  let i ← lane / 64#usize
  let i1 ← Slice.index_usize x i
  let i2 ← lane % 64#usize
  let i3 ← i1 >>> i2
  ok (i3 &&& 1#u64)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_lanes]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_lanes_loop.body
  («to» : Std.Usize) (x : Slice Std.U64) («from» : Std.Usize) (len : Std.Usize)
  (out : Slice Std.U64) (done1 : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) (Slice Std.U64))
  := do
  if done1 < len
  then
    let a ← «from» + done1
    let b ← «to» + done1
    let i ← b % 64#usize
    let i1 ← 64#usize - i
    let i2 ← len - done1
    let take ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let i3 ← a / 64#usize
    let i4 ← Slice.index_usize x i3
    let i5 ← a % 64#usize
    let v ← i4 >>> i5
    let i6 ← a % 64#usize
    let i7 ← i6 + take
    let v1 ←
      if i7 > 64#usize
      then
        do
        let i8 ← a / 64#usize
        let i9 ← i8 + 1#usize
        let i10 ← Slice.index_usize x i9
        let i11 ← a % 64#usize
        let i12 ← 64#usize - i11
        let i13 ← i10 <<< i12
        ok (v ||| i13)
      else ok v
    let i8 ← base.mask take
    let i9 ← lift (v1 &&& i8)
    let i10 ← b % 64#usize
    let i11 ← i9 <<< i10
    let i12 ← b / 64#usize
    let i13 ← Slice.index_usize out i12
    let i14 ← lift (i13 ^^^ i11)
    let s ← Slice.update out i12 i14
    let done2 ← done1 + take
    ok (cont (s, done2))
  else ok (done out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_lanes]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_lanes_loop
  (out : Slice Std.U64) («to» : Std.Usize) (x : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) (done1 : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (out1, done2) =>
      base.Bit.Insts.Large_engineBaseBaseU64.add_lanes_loop.body «to» x «from»
      len out1 done2)
    (out, done1)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_lanes]:
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_lanes
  (out : Slice Std.U64) («to» : Std.Usize) (x : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  base.Bit.Insts.Large_engineBaseBaseU64.add_lanes_loop out «to» x «from» len
    0#usize

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_bits]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_bits
  (out : Slice Std.U64) («to» : Std.Usize) (x : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  base.Bit.Insts.Large_engineBaseBaseU64.add_lanes out «to» x «from» len

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::word]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.word
  (x : Slice Std.U64) (i : Std.Usize) : Result Std.U64 := do
  Slice.index_usize x i

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::fill]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.fill
  (out : Slice Std.U64) (count : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← lift (value &&& 1#u64)
  let i1 ← core.num.U64.wrapping_neg i
  let out1 ← core.slice.Slice.fill core.clone.CloneU64 out i1
  let b ← core.num.Usize.is_multiple_of count 64#usize
  if b
  then ok out1
  else
    let i2 ← count % 64#usize
    let i3 ← base.mask i2
    let i4 ← count / 64#usize
    let i5 ← Slice.index_usize out1 i4
    let i6 ← lift (i5 &&& i3)
    Slice.update out1 i4 i6

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_rows
  (out : Slice Std.U64) (rows : ((Slice Std.U64) × (Slice Std.U64)))
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (s, s1) := rows
  let (s2, _) ← core.slice.Slice.as_chunks 8#usize x
  base.bit_rows out s s1 s2

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::BLOCK]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.BLOCK : Std.Usize := 8#usize

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_product]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_product_loop.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← lift (i1 &&& i2)
    let i4 ← Slice.index_usize out i
    let i5 ← lift (i4 ^^^ i3)
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_product]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineBaseBaseU64.add_product_loop.body x y iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_product]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_product
  (out : Slice Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  base.Bit.Insts.Large_engineBaseBaseU64.add_product_loop
    { start := 0#usize, «end» := i } out x y

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_scaled]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_scaled_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize out i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_scaled]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) =>
      base.Bit.Insts.Large_engineBaseBaseU64.add_scaled_loop.body x iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add_scaled]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_scaled
  (out : Slice Std.U64) (x : Slice Std.U64) (a : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← lift (a &&& 1#u64)
  let i1 ← if i = 1#u64
           then ok (Slice.len out)
           else ok 0#usize
  base.Bit.Insts.Large_engineBaseBaseU64.add_scaled_loop
    { start := 0#usize, «end» := i1 } out x

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::of]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.of
  (a : Std.U64) : Result Std.U64 := do
  ok (a &&& 1#u64)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::inverse]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.inverse
  (a : Std.U64) : Result Std.U64 := do
  ok a

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::unit]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.unit
  (a : Std.U64) : Result Bool := do
  ok (a = 1#u64)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::mul]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.mul
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (a &&& b)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::neg]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.neg
  (a : Std.U64) : Result Std.U64 := do
  ok a

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::add]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (a ^^^ b)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::words]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.words
  (count : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil count 64#usize

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}::RING]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64.RING : base.Ring := base.Ring.Bit

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Bit}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseBaseU64 : base.Base base.Bit Std.U64 := {
  RING := ok base.Bit.Insts.Large_engineBaseBaseU64.RING
  BLOCK := ok base.Bit.Insts.Large_engineBaseBaseU64.BLOCK
  coremarkerCopyInst := base.Bit.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := U64.Insts.ZeroizeDefaultIsZeroes
  corecmpPartialEqInst := core.cmp.PartialEqU64
  corefmtDebugInst := core.fmt.DebugU64
  words := base.Bit.Insts.Large_engineBaseBaseU64.words
  add := base.Bit.Insts.Large_engineBaseBaseU64.add
  neg := base.Bit.Insts.Large_engineBaseBaseU64.neg
  mul := base.Bit.Insts.Large_engineBaseBaseU64.mul
  unit := base.Bit.Insts.Large_engineBaseBaseU64.unit
  inverse := base.Bit.Insts.Large_engineBaseBaseU64.inverse
  of := base.Bit.Insts.Large_engineBaseBaseU64.of
  add_scaled := base.Bit.Insts.Large_engineBaseBaseU64.add_scaled
  add_product := base.Bit.Insts.Large_engineBaseBaseU64.add_product
  add_rows := base.Bit.Insts.Large_engineBaseBaseU64.add_rows
  add_high := base.Bit.Insts.Large_engineBaseBaseU64.add_high
  high := base.Bit.Insts.Large_engineBaseBaseU64.high
  put_high := base.Bit.Insts.Large_engineBaseBaseU64.put_high
  fill := base.Bit.Insts.Large_engineBaseBaseU64.fill
  add_lanes := base.Bit.Insts.Large_engineBaseBaseU64.add_lanes
  word := base.Bit.Insts.Large_engineBaseBaseU64.word
  add_bits := base.Bit.Insts.Large_engineBaseBaseU64.add_bits
  get := base.Bit.Insts.Large_engineBaseBaseU64.get
  put := base.Bit.Insts.Large_engineBaseBaseU64.put
  draw := base.Bit.Insts.Large_engineBaseBaseU64.draw
  encode := base.Bit.Insts.Large_engineBaseBaseU64.encode
  decode := base.Bit.Insts.Large_engineBaseBaseU64.decode
}

/-- [large_engine::base::small_rows]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.small_rows_loop0_loop0.body
  (first : Std.U32) (second : Std.U32) (block : Array Std.U32 32#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 32#usize)
  (b : Array Std.U32 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    32#usize) × (Array Std.U32 32#usize)) ((Array Std.U32 32#usize) × (Array
    Std.U32 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize block i
    let i3 ← lift (core.num.U32.wrapping_mul i2 first)
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let a1 ← Array.update a i i4
    let i5 ← Array.index_usize b i
    let i6 ← Array.index_usize block i
    let i7 ← lift (core.num.U32.wrapping_mul i6 second)
    let i8 ← lift (core.num.U32.wrapping_add i5 i7)
    let a2 ← Array.update b i i8
    ok (cont (iter1, a1, a2))

/-- [large_engine::base::small_rows]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.small_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 32#usize)
  (b : Array Std.U32 32#usize) (first : Std.U32) (second : Std.U32)
  (block : Array Std.U32 32#usize) :
  Result ((Array Std.U32 32#usize) × (Array Std.U32 32#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.small_rows_loop0_loop0.body first second block
      iter1 a1 b1)
    (iter, a, b)

/-- [large_engine::base::small_rows]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.small_rows_loop0.body
  (x : Slice (Array Std.U32 32#usize)) (upper : Slice Std.U64)
  (lower : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 32#usize) (b : Array Std.U32 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    32#usize) × (Array Std.U32 32#usize)) ((Array Std.U32 32#usize) × (Array
    Std.U32 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some c =>
    let i ← Slice.index_usize upper c
    let first ← lift (UScalar.cast .U32 i)
    let i1 ← Slice.index_usize lower c
    let second ← lift (UScalar.cast .U32 i1)
    let block ← Slice.index_usize x c
    let (a1, b1) ←
      base.small_rows_loop0_loop0 { start := 0#usize, «end» := 32#usize } a b
        first second block
    ok (cont (iter1, a1, b1))

/-- [large_engine::base::small_rows]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.small_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 32#usize))
  (a : Array Std.U32 32#usize) (b : Array Std.U32 32#usize)
  (upper : Slice Std.U64) (lower : Slice Std.U64) :
  Result ((Array Std.U32 32#usize) × (Array Std.U32 32#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.small_rows_loop0.body x upper lower iter1 a1
      b1)
    (iter, a, b)

/-- [large_engine::base::small_rows]: loop body 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.small_rows_loop1.body
  (a : Array Std.U32 32#usize) (b : Array Std.U32 32#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Array.index_usize a i
    let i3 ← lift (core.num.U32.wrapping_add i1 i2)
    let out1 ← Slice.update out i i3
    let i4 ← 32#usize + i
    let i5 ← Slice.index_usize out1 i4
    let i6 ← Array.index_usize b i
    let i7 ← lift (core.num.U32.wrapping_add i5 i6)
    let i8 ← 32#usize + i
    let s ← Slice.update out1 i8 i7
    ok (cont (iter1, s))

/-- [large_engine::base::small_rows]: loop 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.small_rows_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (a : Array Std.U32 32#usize) (b : Array Std.U32 32#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => base.small_rows_loop1.body a b iter1 out1)
    (iter, out)

/-- [large_engine::base::small_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.small_rows
  (out : Slice Std.U32) (upper : Slice Std.U64) (lower : Slice Std.U64)
  (x : Slice (Array Std.U32 32#usize)) :
  Result (Slice Std.U32)
  := do
  let a := Array.repeat 32#usize 0#u32
  let b := Array.repeat 32#usize 0#u32
  let i := Slice.len x
  let upper1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) upper { «end» := i }
  let i1 := Slice.len x
  let lower1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) lower { «end» := i1 }
  let i2 := Slice.len x
  let (a1, b1) ←
    base.small_rows_loop0 { start := 0#usize, «end» := i2 } x a b upper1 lower1
  base.small_rows_loop1 { start := 0#usize, «end» := 32#usize } out a1 b1

/-- [large_engine::base::wide_rows]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.wide_rows_loop0_loop0.body
  (first : Std.U64) (second : Std.U64) (block : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) ((Array Std.U64 8#usize) × (Array
    Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize block i
    let i3 ← lift (core.num.U64.wrapping_mul i2 first)
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let a1 ← Array.update a i i4
    let i5 ← Array.index_usize b i
    let i6 ← Array.index_usize block i
    let i7 ← lift (core.num.U64.wrapping_mul i6 second)
    let i8 ← lift (core.num.U64.wrapping_add i5 i7)
    let a2 ← Array.update b i i8
    ok (cont (iter1, a1, a2))

/-- [large_engine::base::wide_rows]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.wide_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) (first : Std.U64) (second : Std.U64)
  (block : Array Std.U64 8#usize) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.wide_rows_loop0_loop0.body first second block
      iter1 a1 b1)
    (iter, a, b)

/-- [large_engine::base::wide_rows]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.wide_rows_loop0.body
  (x : Slice (Array Std.U64 8#usize)) (upper : Slice Std.U64)
  (lower : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) ((Array Std.U64 8#usize) × (Array
    Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some c =>
    let first ← Slice.index_usize upper c
    let second ← Slice.index_usize lower c
    let block ← Slice.index_usize x c
    let (a1, b1) ←
      base.wide_rows_loop0_loop0 { start := 0#usize, «end» := 8#usize } a b
        first second block
    ok (cont (iter1, a1, b1))

/-- [large_engine::base::wide_rows]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.wide_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize))
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (upper : Slice Std.U64) (lower : Slice Std.U64) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.wide_rows_loop0.body x upper lower iter1 a1
      b1)
    (iter, a, b)

/-- [large_engine::base::wide_rows]: loop body 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.wide_rows_loop1.body
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Array.index_usize a i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let out1 ← Slice.update out i i3
    let i4 ← 8#usize + i
    let i5 ← Slice.index_usize out1 i4
    let i6 ← Array.index_usize b i
    let i7 ← lift (core.num.U64.wrapping_add i5 i6)
    let i8 ← 8#usize + i
    let s ← Slice.update out1 i8 i7
    ok (cont (iter1, s))

/-- [large_engine::base::wide_rows]: loop 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.wide_rows_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => base.wide_rows_loop1.body a b iter1 out1)
    (iter, out)

/-- [large_engine::base::wide_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.wide_rows
  (out : Slice Std.U64) (upper : Slice Std.U64) (lower : Slice Std.U64)
  (x : Slice (Array Std.U64 8#usize)) :
  Result (Slice Std.U64)
  := do
  let a := Array.repeat 8#usize 0#u64
  let b := Array.repeat 8#usize 0#u64
  let i := Slice.len x
  let upper1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) upper { «end» := i }
  let i1 := Slice.len x
  let lower1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) lower { «end» := i1 }
  let i2 := Slice.len x
  let (a1, b1) ←
    base.wide_rows_loop0 { start := 0#usize, «end» := i2 } x a b upper1 lower1
  base.wide_rows_loop1 { start := 0#usize, «end» := 8#usize } out a1 b1

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::decode]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.decode_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U128) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize × Std.Usize) (Std.U128 × Std.Usize
    × Std.Usize))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let have1 ← «have» + 8#usize
    let at1 ← «at» + 1#usize
    ok (cont (held1, have1, at1))
  else ok (done (held, «have», «at»))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::decode]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.decode_loop0_loop0
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U128) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.U128 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, have1, at1) =>
      base.Small.Insts.Large_engineBaseBaseU32.decode_loop0_loop0.body b bits
      held1 have1 at1)
    (held, «have», «at»)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::decode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.decode_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) (held : Std.U128) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.U128 × Std.Usize × Std.Usize) ((Slice Std.U32) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held))
  | some i =>
    let (held1, have1, at1) ←
      base.Small.Insts.Large_engineBaseBaseU32.decode_loop0_loop0 b bits held
        «have» «at»
    let i1 ← lift (UScalar.cast .U64 held1)
    let i2 ← base.mask bits
    let i3 ← lift (i1 &&& i2)
    let i4 ← lift (UScalar.cast .U32 i3)
    let s ← Slice.update out i i4
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, s, held2, have2, at1))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::decode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Slice Std.U32) (bits : Std.Usize) (held : Std.U128)
  («have» : Std.Usize) («at» : Std.Usize) :
  Result ((Slice Std.U32) × Std.U128)
  := do
  loop
    (fun (iter1, out1, held1, have1, at1) =>
      base.Small.Insts.Large_engineBaseBaseU32.decode_loop0.body b bits iter1
      out1 held1 have1 at1)
    (iter, out, held, «have», «at»)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::decode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.decode
  (b : Slice Std.U8) (out : Slice Std.U32) (count : Std.Usize)
  (bits : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let i := Slice.len b
  let i1 ← seed_engine.wire.bytes count bits
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, out)
  else
    let (out1, held) ←
      base.Small.Insts.Large_engineBaseBaseU32.decode_loop0
        { start := 0#usize, «end» := count } b out bits 0#u128 0#usize 0#usize
    if held = 0#u128
    then ok (core.result.Result.Ok (), out1)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, out1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::encode]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.encode_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) («have» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize))
  := do
  if «have» >= 8#usize
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let have1 ← «have» - 8#usize
    ok (cont (out1, held1, have1))
  else ok (done (out, held, «have»))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::encode]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.encode_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
  := do
  loop
    (fun (out1, held1, have1) =>
      base.Small.Insts.Large_engineBaseBaseU32.encode_loop0_loop0.body out1
      held1 have1)
    (out, held, «have»)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::encode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.encode_loop0.body
  (x : Slice Std.U32) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (held : Std.U128) («have» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U128 × Std.Usize) ((alloc.vec.Vec Std.U8) × Std.U128 ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, «have»))
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← base.mask bits
    let i4 ← lift (i2 &&& i3)
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← i5 <<< «have»
    let held1 ← lift (held ||| i6)
    let have1 ← «have» + bits
    let (out1, held2, have2) ←
      base.Small.Insts.Large_engineBaseBaseU32.encode_loop0_loop0 out held1
        have1
    ok (cont (iter1, out1, held2, have2))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::encode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice Std.U32) (bits : Std.Usize) (held : Std.U128) («have» : Std.Usize)
  :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
  := do
  loop
    (fun (iter1, out1, held1, have1) =>
      base.Small.Insts.Large_engineBaseBaseU32.encode_loop0.body x bits iter1
      out1 held1 have1)
    (iter, out, held, «have»)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::encode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.encode
  (out : alloc.vec.Vec Std.U8) (x : Slice Std.U32) (count : Std.Usize)
  (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← seed_engine.wire.bytes count bits
  let out1 ← alloc.vec.Vec.reserve Global out i
  let (out2, held, «have») ←
    base.Small.Insts.Large_engineBaseBaseU32.encode_loop0
      { start := 0#usize, «end» := count } out1 x bits 0#u128 0#usize
  if «have» > 0#usize
  then let i1 ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out2 i1
  else ok out2

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::draw]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.draw_loop.body
  (bits : Std.Usize) (each : Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i1 ← each * i
    let i2 ← each * i
    let i3 ← i2 + 8#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i4 ← lift (core.num.U64.from_le_bytes word1)
    let i5 ← base.mask bits
    let i6 ← lift (i4 &&& i5)
    let i7 ← lift (UScalar.cast .U32 i6)
    let s3 ← Slice.update out i i7
    ok (cont (iter1, s3))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::draw]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.draw_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (bits : Std.Usize) (each : Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineBaseBaseU32.draw_loop.body bits each bytes
      iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::draw]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.draw
  (s : mldsa.keccak.Stream) (out : Slice Std.U32) (count : Std.Usize)
  (bits : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let each ← core.num.Usize.div_ceil bits 8#usize
  let i ← each * count
  let i1 ← i + 8#usize
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← each * count
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := i2 }
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let bytes1 := index_mut_back s3
  let out1 ←
    base.Small.Insts.Large_engineBaseBaseU32.draw_loop
      { start := 0#usize, «end» := count } out bits each bytes1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s2, out1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::put]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.put
  (x : Slice Std.U32) (lane : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i ← Slice.index_usize x lane
  let i1 ← lift (UScalar.cast .U32 value)
  let i2 ← lift (core.num.U32.wrapping_add i i1)
  Slice.update x lane i2

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::get]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.get
  (x : Slice Std.U32) (lane : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize x lane
  ok (UScalar.cast .U64 i)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_lanes]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_lanes_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U32.wrapping_add i1 i2)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_lanes]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineBaseBaseU32.add_lanes_loop.body x iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_lanes]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_lanes
  (out : Slice Std.U32) («to» : Std.Usize) (x : Slice Std.U32)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i ← «to» + len
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
      { start := «to», «end» := i }
  let i1 ← «from» + len
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) x { start := «from», «end» := i1 }
  let out2 ←
    base.Small.Insts.Large_engineBaseBaseU32.add_lanes_loop
      { start := 0#usize, «end» := len } out1 x1
  ok (index_mut_back out2)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::fill]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.fill
  (out : Slice Std.U32) (count : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U32)
  := do
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) out
      { «end» := count }
  let i ← lift (UScalar.cast .U32 value)
  let s1 ← core.slice.Slice.fill core.clone.CloneU32 s i
  ok (index_mut_back s1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_rows
  (out : Slice Std.U32) (rows : ((Slice Std.U64) × (Slice Std.U64)))
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (s, s1) := rows
  let (s2, _) ← core.slice.Slice.as_chunks 32#usize x
  base.small_rows out s s1 s2

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::BLOCK]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.BLOCK : Std.Usize := 32#usize

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_product]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_product_loop.body
  (x : Slice Std.U32) (y : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← Slice.index_usize y i
    let i4 ← lift (core.num.U32.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U32.wrapping_add i1 i4)
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_product]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (x : Slice Std.U32) (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineBaseBaseU32.add_product_loop.body x y iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_product]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_product
  (out : Slice Std.U32) (x : Slice Std.U32) (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x { «end» := i }
  let i1 := Slice.len out
  let y1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) y { «end» := i1 }
  let i2 := Slice.len out
  base.Small.Insts.Large_engineBaseBaseU32.add_product_loop
    { start := 0#usize, «end» := i2 } out x1 y1

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_scaled]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_scaled_loop.body
  (a : Std.U64) (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U32 a)
    let i4 ← lift (core.num.U32.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U32.wrapping_add i1 i4)
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_scaled]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) (a : Std.U64)
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) =>
      base.Small.Insts.Large_engineBaseBaseU32.add_scaled_loop.body a x iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add_scaled]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add_scaled
  (out : Slice Std.U32) (x : Slice Std.U32) (a : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x { «end» := i }
  let i1 := Slice.len out
  base.Small.Insts.Large_engineBaseBaseU32.add_scaled_loop
    { start := 0#usize, «end» := i1 } out a x1

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::of]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.of
  (a : Std.U64) : Result Std.U64 := do
  ok a

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::inverse]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.inverse
  (a : Std.U64) : Result Std.U64 := do
  base.odd_inverse a

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::unit]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.unit
  (a : Std.U64) : Result Bool := do
  let i ← lift (a &&& 1#u64)
  ok (i = 1#u64)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::mul]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.mul
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_mul a b)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::neg]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.neg
  (a : Std.U64) : Result Std.U64 := do
  core.num.U64.wrapping_neg a

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::add]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.add
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_add a b)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::words]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.words
  (count : Std.Usize) : Result Std.Usize := do
  ok count

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}::RING]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32.RING : base.Ring :=
  base.Ring.Small

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Small}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.Large_engineBaseBaseU32 : base.Base base.Small Std.U32
  := {
  RING := ok base.Small.Insts.Large_engineBaseBaseU32.RING
  BLOCK := ok base.Small.Insts.Large_engineBaseBaseU32.BLOCK
  coremarkerCopyInst := base.Small.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := U32.Insts.ZeroizeDefaultIsZeroes
  corecmpPartialEqInst := core.cmp.PartialEqU32
  corefmtDebugInst := core.fmt.DebugU32
  words := base.Small.Insts.Large_engineBaseBaseU32.words
  add := base.Small.Insts.Large_engineBaseBaseU32.add
  neg := base.Small.Insts.Large_engineBaseBaseU32.neg
  mul := base.Small.Insts.Large_engineBaseBaseU32.mul
  unit := base.Small.Insts.Large_engineBaseBaseU32.unit
  inverse := base.Small.Insts.Large_engineBaseBaseU32.inverse
  of := base.Small.Insts.Large_engineBaseBaseU32.of
  add_scaled := base.Small.Insts.Large_engineBaseBaseU32.add_scaled
  add_product := base.Small.Insts.Large_engineBaseBaseU32.add_product
  add_rows := base.Small.Insts.Large_engineBaseBaseU32.add_rows
  add_high := base.Small.Insts.Large_engineBaseBaseU32.add_high
  high := base.Small.Insts.Large_engineBaseBaseU32.high
  put_high := base.Small.Insts.Large_engineBaseBaseU32.put_high
  fill := base.Small.Insts.Large_engineBaseBaseU32.fill
  add_lanes := base.Small.Insts.Large_engineBaseBaseU32.add_lanes
  word := base.Small.Insts.Large_engineBaseBaseU32.word
  add_bits := base.Small.Insts.Large_engineBaseBaseU32.add_bits
  get := base.Small.Insts.Large_engineBaseBaseU32.get
  put := base.Small.Insts.Large_engineBaseBaseU32.put
  draw := base.Small.Insts.Large_engineBaseBaseU32.draw
  encode := base.Small.Insts.Large_engineBaseBaseU32.encode
  decode := base.Small.Insts.Large_engineBaseBaseU32.decode
}

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::decode]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U128) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize × Std.Usize) (Std.U128 × Std.Usize
    × Std.Usize))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let have1 ← «have» + 8#usize
    let at1 ← «at» + 1#usize
    ok (cont (held1, have1, at1))
  else ok (done (held, «have», «at»))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::decode]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0_loop0
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U128) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.U128 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, have1, at1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0_loop0.body b bits
      held1 have1 at1)
    (held, «have», «at»)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::decode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) (held : Std.U128) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.U128 × Std.Usize × Std.Usize) ((Slice Std.U64) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held))
  | some i =>
    let (held1, have1, at1) ←
      base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0_loop0 b bits held
        «have» «at»
    let i1 ← lift (UScalar.cast .U64 held1)
    let i2 ← base.mask bits
    let i3 ← lift (i1 &&& i2)
    let s ← Slice.update out i i3
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, s, held2, have2, at1))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::decode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Slice Std.U64) (bits : Std.Usize) (held : Std.U128)
  («have» : Std.Usize) («at» : Std.Usize) :
  Result ((Slice Std.U64) × Std.U128)
  := do
  loop
    (fun (iter1, out1, held1, have1, at1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0.body b bits iter1
      out1 held1 have1 at1)
    (iter, out, held, «have», «at»)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::decode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.decode
  (b : Slice Std.U8) (out : Slice Std.U64) (count : Std.Usize)
  (bits : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let i := Slice.len b
  let i1 ← seed_engine.wire.bytes count bits
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, out)
  else
    let (out1, held) ←
      base.Wide.Insts.Large_engineBaseBaseU64.decode_loop0
        { start := 0#usize, «end» := count } b out bits 0#u128 0#usize 0#usize
    if held = 0#u128
    then ok (core.result.Result.Ok (), out1)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, out1)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::encode]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) («have» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize))
  := do
  if «have» >= 8#usize
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let have1 ← «have» - 8#usize
    ok (cont (out1, held1, have1))
  else ok (done (out, held, «have»))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::encode]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
  := do
  loop
    (fun (out1, held1, have1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0_loop0.body out1
      held1 have1)
    (out, held, «have»)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::encode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0.body
  (x : Slice Std.U64) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (held : Std.U128) («have» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U128 × Std.Usize) ((alloc.vec.Vec Std.U8) × Std.U128 ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, «have»))
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← base.mask bits
    let i3 ← lift (i1 &&& i2)
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i4 <<< «have»
    let held1 ← lift (held ||| i5)
    let have1 ← «have» + bits
    let (out1, held2, have2) ←
      base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0_loop0 out held1
        have1
    ok (cont (iter1, out1, held2, have2))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::encode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice Std.U64) (bits : Std.Usize) (held : Std.U128) («have» : Std.Usize)
  :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
  := do
  loop
    (fun (iter1, out1, held1, have1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0.body x bits iter1
      out1 held1 have1)
    (iter, out, held, «have»)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::encode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.encode
  (out : alloc.vec.Vec Std.U8) (x : Slice Std.U64) (count : Std.Usize)
  (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← seed_engine.wire.bytes count bits
  let out1 ← alloc.vec.Vec.reserve Global out i
  let (out2, held, «have») ←
    base.Wide.Insts.Large_engineBaseBaseU64.encode_loop0
      { start := 0#usize, «end» := count } out1 x bits 0#u128 0#usize
  if «have» > 0#usize
  then let i1 ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out2 i1
  else ok out2

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::draw]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.draw_loop.body
  (bits : Std.Usize) (each : Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i1 ← each * i
    let i2 ← each * i
    let i3 ← i2 + 8#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i4 ← lift (core.num.U64.from_le_bytes word1)
    let i5 ← base.mask bits
    let i6 ← lift (i4 &&& i5)
    let s3 ← Slice.update out i i6
    ok (cont (iter1, s3))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::draw]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.draw_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (bits : Std.Usize) (each : Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.draw_loop.body bits each bytes
      iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::draw]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.draw
  (s : mldsa.keccak.Stream) (out : Slice Std.U64) (count : Std.Usize)
  (bits : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U64))
  := do
  let each ← core.num.Usize.div_ceil bits 8#usize
  let i ← each * count
  let i1 ← i + 8#usize
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← each * count
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := i2 }
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let bytes1 := index_mut_back s3
  let out1 ←
    base.Wide.Insts.Large_engineBaseBaseU64.draw_loop
      { start := 0#usize, «end» := count } out bits each bytes1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s2, out1)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::put]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.put
  (x : Slice Std.U64) (lane : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← Slice.index_usize x lane
  let i1 ← lift (core.num.U64.wrapping_add i value)
  Slice.update x lane i1

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::get]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.get
  (x : Slice Std.U64) (lane : Std.Usize) : Result Std.U64 := do
  Slice.index_usize x lane

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_lanes]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_lanes_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_lanes]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.add_lanes_loop.body x iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_lanes]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_lanes
  (out : Slice Std.U64) («to» : Std.Usize) (x : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i ← «to» + len
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
      { start := «to», «end» := i }
  let i1 ← «from» + len
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) x { start := «from», «end» := i1 }
  let out2 ←
    base.Wide.Insts.Large_engineBaseBaseU64.add_lanes_loop
      { start := 0#usize, «end» := len } out1 x1
  ok (index_mut_back out2)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::fill]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.fill
  (out : Slice Std.U64) (count : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U64)
  := do
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) out
      { «end» := count }
  let s1 ← core.slice.Slice.fill core.clone.CloneU64 s value
  ok (index_mut_back s1)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_rows
  (out : Slice Std.U64) (rows : ((Slice Std.U64) × (Slice Std.U64)))
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (s, s1) := rows
  let (s2, _) ← core.slice.Slice.as_chunks 8#usize x
  base.wide_rows out s s1 s2

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::BLOCK]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.BLOCK : Std.Usize := 8#usize

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_product]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_product_loop.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← Slice.index_usize y i
    let i4 ← lift (core.num.U64.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U64.wrapping_add i1 i4)
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_product]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.add_product_loop.body x y iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_product]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_product
  (out : Slice Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) x { «end» := i }
  let i1 := Slice.len out
  let y1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) y { «end» := i1 }
  let i2 := Slice.len out
  base.Wide.Insts.Large_engineBaseBaseU64.add_product_loop
    { start := 0#usize, «end» := i2 } out x1 y1

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_scaled]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_scaled_loop.body
  (a : Std.U64) (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_mul i2 a)
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let s ← Slice.update out i i4
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_scaled]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) (a : Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) =>
      base.Wide.Insts.Large_engineBaseBaseU64.add_scaled_loop.body a x iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add_scaled]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add_scaled
  (out : Slice Std.U64) (x : Slice Std.U64) (a : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) x { «end» := i }
  let i1 := Slice.len out
  base.Wide.Insts.Large_engineBaseBaseU64.add_scaled_loop
    { start := 0#usize, «end» := i1 } out a x1

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::of]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.of
  (a : Std.U64) : Result Std.U64 := do
  ok a

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::inverse]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.inverse
  (a : Std.U64) : Result Std.U64 := do
  base.odd_inverse a

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::unit]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.unit
  (a : Std.U64) : Result Bool := do
  let i ← lift (a &&& 1#u64)
  ok (i = 1#u64)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::mul]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.mul
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_mul a b)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::neg]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.neg
  (a : Std.U64) : Result Std.U64 := do
  core.num.U64.wrapping_neg a

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::add]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.add
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_add a b)

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::words]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.words
  (count : Std.Usize) : Result Std.Usize := do
  ok count

/-- [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}::RING]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64.RING : base.Ring := base.Ring.Wide

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Base<u64> for large_engine::base::Wide}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseBaseU64 : base.Base base.Wide Std.U64 := {
  RING := ok base.Wide.Insts.Large_engineBaseBaseU64.RING
  BLOCK := ok base.Wide.Insts.Large_engineBaseBaseU64.BLOCK
  coremarkerCopyInst := base.Wide.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := U64.Insts.ZeroizeDefaultIsZeroes
  corecmpPartialEqInst := core.cmp.PartialEqU64
  corefmtDebugInst := core.fmt.DebugU64
  words := base.Wide.Insts.Large_engineBaseBaseU64.words
  add := base.Wide.Insts.Large_engineBaseBaseU64.add
  neg := base.Wide.Insts.Large_engineBaseBaseU64.neg
  mul := base.Wide.Insts.Large_engineBaseBaseU64.mul
  unit := base.Wide.Insts.Large_engineBaseBaseU64.unit
  inverse := base.Wide.Insts.Large_engineBaseBaseU64.inverse
  of := base.Wide.Insts.Large_engineBaseBaseU64.of
  add_scaled := base.Wide.Insts.Large_engineBaseBaseU64.add_scaled
  add_product := base.Wide.Insts.Large_engineBaseBaseU64.add_product
  add_rows := base.Wide.Insts.Large_engineBaseBaseU64.add_rows
  add_high := base.Wide.Insts.Large_engineBaseBaseU64.add_high
  high := base.Wide.Insts.Large_engineBaseBaseU64.high
  put_high := base.Wide.Insts.Large_engineBaseBaseU64.put_high
  fill := base.Wide.Insts.Large_engineBaseBaseU64.fill
  add_lanes := base.Wide.Insts.Large_engineBaseBaseU64.add_lanes
  word := base.Wide.Insts.Large_engineBaseBaseU64.word
  add_bits := base.Wide.Insts.Large_engineBaseBaseU64.add_bits
  get := base.Wide.Insts.Large_engineBaseBaseU64.get
  put := base.Wide.Insts.Large_engineBaseBaseU64.put
  draw := base.Wide.Insts.Large_engineBaseBaseU64.draw
  encode := base.Wide.Insts.Large_engineBaseBaseU64.encode
  decode := base.Wide.Insts.Large_engineBaseBaseU64.decode
}

/-- [large_engine::base::signed]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.signed (a : Std.U64) : Result Std.U128 := do
  let i ← lift (UScalar.hcast .I64 a)
  ok (IScalar.hcast .U128 i)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::decode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.decode_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let word := Array.repeat 16#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) word
        { «end» := 13#usize }
    let i1 ← 13#usize * i
    let i2 ← i + 1#usize
    let i3 ← 13#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := index_mut_back s2
    let i4 ← lift (core.num.U128.from_le_bytes word1)
    let s3 ← Slice.update out i i4
    ok (cont (iter1, s3))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::decode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.decode_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.decode_loop.body b iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::decode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.decode
  (b : Slice Std.U8) (out : Slice Std.U128) (count : Std.Usize) (i : Std.Usize)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U128))
  := do
  let i1 := Slice.len b
  let i2 ← 13#usize * count
  if i1 != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, out)
  else
    let out1 ←
      base.Huge.Insts.Large_engineBaseBaseU128.decode_loop
        { start := 0#usize, «end» := count } b out
    ok (core.result.Result.Ok (), out1)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::encode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.encode_loop.body
  (x : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let a ← lift (core.num.U128.to_le_bytes i1)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 13#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::encode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.encode_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice Std.U128) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.encode_loop.body x iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::encode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.encode
  (out : alloc.vec.Vec Std.U8) (x : Slice Std.U128) (count : Std.Usize)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i1 ← 13#usize * count
  let out1 ← alloc.vec.Vec.reserve Global out i1
  base.Huge.Insts.Large_engineBaseBaseU128.encode_loop
    { start := 0#usize, «end» := count } out1 x

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::draw]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.draw
  (s : mldsa.keccak.Stream) (out : Slice Std.U128) (count : Std.Usize)
  (i : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U128))
  := do
  let i1 ← 13#usize * count
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let bytes1 := deref_mut_back s3
  let s4 := alloc.vec.Vec.deref bytes1
  let (_, out1) ←
    base.Huge.Insts.Large_engineBaseBaseU128.decode s4 out count 104#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s2, out1)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::put]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.put
  (x : Slice Std.U128) (lane : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U128)
  := do
  let i ← Slice.index_usize x lane
  let i1 ← lift (UScalar.cast .U128 value)
  let i2 ← lift (core.num.U128.wrapping_add i i1)
  Slice.update x lane i2

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::get]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.get
  (x : Slice Std.U128) (lane : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize x lane
  ok (UScalar.cast .U64 i)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_lanes]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_lanes_loop.body
  («to» : Std.Usize) (x : Slice Std.U128) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «to» + i
    let i2 ← Slice.index_usize out i1
    let i3 ← «from» + i
    let i4 ← Slice.index_usize x i3
    let i5 ← lift (core.num.U128.wrapping_add i2 i4)
    let i6 ← «to» + i
    let s ← Slice.update out i6 i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_lanes]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128)
  («to» : Std.Usize) (x : Slice Std.U128) («from» : Std.Usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_lanes_loop.body «to» x
      «from» iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_lanes]:
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_lanes
  (out : Slice Std.U128) («to» : Std.Usize) (x : Slice Std.U128)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U128)
  := do
  base.Huge.Insts.Large_engineBaseBaseU128.add_lanes_loop
    { start := 0#usize, «end» := len } out «to» x «from»

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::fill]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.fill
  (out : Slice Std.U128) (count : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U128)
  := do
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U128) out
      { «end» := count }
  let i ← base.signed value
  let s1 ← core.slice.Slice.fill core.clone.CloneU128 s i
  ok (index_mut_back s1)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::put_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.put_high
  (x : Slice Std.U128) (lane : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U128)
  := do
  let i ← Slice.index_usize x lane
  let i1 ← lift (UScalar.cast .U128 value)
  let i2 ← i1 <<< 64#i32
  let i3 ← lift (core.num.U128.wrapping_add i i2)
  Slice.update x lane i3

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.high
  (x : Slice Std.U128) (lane : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize x lane
  let i1 ← i >>> 64#i32
  ok (UScalar.cast .U64 i1)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_high]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0_loop0.body
  (s : Slice Std.U64) (s1 : Slice Std.U64) (x : Slice Std.U128) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← 4#usize * c
    let i3 ← i2 + i
    let i4 ← Slice.index_usize x i3
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← Slice.index_usize s c
    let i7 ← lift (core.num.U64.wrapping_mul i5 i6)
    let i8 ← lift (core.num.U64.wrapping_add i1 i7)
    let sums1 ← Array.update sums i i8
    let i9 ← 4#usize + i
    let i10 ← Array.index_usize sums1 i9
    let i11 ← 4#usize * c
    let i12 ← i11 + i
    let i13 ← Slice.index_usize x i12
    let i14 ← lift (UScalar.cast .U64 i13)
    let i15 ← Slice.index_usize s1 c
    let i16 ← lift (core.num.U64.wrapping_mul i14 i15)
    let i17 ← lift (core.num.U64.wrapping_add i10 i16)
    let i18 ← 4#usize + i
    let a ← Array.update sums1 i18 i17
    ok (cont (iter1, a))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_high]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U64)
  (s1 : Slice Std.U64) (x : Slice Std.U128) (sums : Array Std.U64 8#usize)
  (c : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, sums1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0_loop0.body s s1 x
      c iter1 sums1)
    (iter, sums)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_high]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0.body
  (s : Slice Std.U64) (s1 : Slice Std.U64) (x : Slice Std.U128)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let sums1 ←
      base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0_loop0
        { start := 0#usize, «end» := 4#usize } s s1 x sums c
    ok (cont (iter1, sums1))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_high]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U64)
  (s1 : Slice Std.U64) (x : Slice Std.U128) (sums : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, sums1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0.body s s1 x iter1
      sums1)
    (iter, sums)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_high]: loop body 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop1.body
  (sums : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Array.index_usize sums i
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i3 <<< 64#i32
    let i5 ← lift (core.num.U128.wrapping_add i1 i4)
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_high]: loop 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128)
  (sums : Array Std.U64 8#usize) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop1.body sums iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_high]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_high
  (out : Slice Std.U128) (rows : ((Slice Std.U64) × (Slice Std.U64)))
  (x : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  let (s, s1) := rows
  let sums := Array.repeat 8#usize 0#u64
  let i := Slice.len x
  let i1 ← i / 4#usize
  let sums1 ←
    base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop0
      { start := 0#usize, «end» := i1 } s s1 x sums
  base.Huge.Insts.Large_engineBaseBaseU128.add_high_loop1
    { start := 0#usize, «end» := 8#usize } out sums1

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_rows]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0_loop0.body
  (x : Slice Std.U128) (c : Std.Usize) (first : Std.U128) (second : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← 4#usize * c
    let i3 ← i2 + i
    let i4 ← Slice.index_usize x i3
    let i5 ← lift (core.num.U128.wrapping_mul i4 first)
    let i6 ← lift (core.num.U128.wrapping_add i1 i5)
    let out1 ← Slice.update out i i6
    let i7 ← 4#usize + i
    let i8 ← Slice.index_usize out1 i7
    let i9 ← 4#usize * c
    let i10 ← i9 + i
    let i11 ← Slice.index_usize x i10
    let i12 ← lift (core.num.U128.wrapping_mul i11 second)
    let i13 ← lift (core.num.U128.wrapping_add i8 i12)
    let i14 ← 4#usize + i
    let s ← Slice.update out1 i14 i13
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_rows]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128)
  (x : Slice Std.U128) (c : Std.Usize) (first : Std.U128) (second : Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0_loop0.body x c
      first second iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_rows]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0.body
  (s : Slice Std.U64) (s1 : Slice Std.U64) (x : Slice Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize s c
    let first ← base.signed i
    let i1 ← Slice.index_usize s1 c
    let second ← base.signed i1
    let out1 ←
      base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0_loop0
        { start := 0#usize, «end» := 4#usize } out x c first second
    ok (cont (iter1, out1))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_rows]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128)
  (s : Slice Std.U64) (s1 : Slice Std.U64) (x : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0.body s s1 x iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_rows
  (out : Slice Std.U128) (rows : ((Slice Std.U64) × (Slice Std.U64)))
  (x : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  let (s, s1) := rows
  let i := Slice.len x
  let i1 ← i / 4#usize
  base.Huge.Insts.Large_engineBaseBaseU128.add_rows_loop0
    { start := 0#usize, «end» := i1 } out s s1 x

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::BLOCK]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.BLOCK : Std.Usize := 4#usize

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_product]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_product_loop.body
  (x : Slice Std.U128) (y : Slice Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← Slice.index_usize y i
    let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U128.wrapping_add i1 i4)
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_product]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128)
  (x : Slice Std.U128) (y : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_product_loop.body x y iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_product]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_product
  (out : Slice Std.U128) (x : Slice Std.U128) (y : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len out
  base.Huge.Insts.Large_engineBaseBaseU128.add_product_loop
    { start := 0#usize, «end» := i } out x y

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_scaled]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_scaled_loop.body
  (x : Slice Std.U128) (a : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← base.signed a
    let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U128.wrapping_add i1 i4)
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_scaled]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128)
  (x : Slice Std.U128) (a : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) =>
      base.Huge.Insts.Large_engineBaseBaseU128.add_scaled_loop.body x a iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add_scaled]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add_scaled
  (out : Slice Std.U128) (x : Slice Std.U128) (a : Std.U64) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len out
  base.Huge.Insts.Large_engineBaseBaseU128.add_scaled_loop
    { start := 0#usize, «end» := i } out x a

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::of]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.of
  (a : Std.U64) : Result Std.U64 := do
  ok a

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::inverse]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.inverse
  (a : Std.U64) : Result Std.U64 := do
  base.odd_inverse a

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::unit]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.unit
  (a : Std.U64) : Result Bool := do
  let i ← lift (a &&& 1#u64)
  ok (i = 1#u64)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::mul]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.mul
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_mul a b)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::neg]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.neg
  (a : Std.U64) : Result Std.U64 := do
  core.num.U64.wrapping_neg a

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::add]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.add
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.wrapping_add a b)

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::words]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.words
  (count : Std.Usize) : Result Std.Usize := do
  ok count

/-- [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}::RING]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128.RING : base.Ring := base.Ring.Huge

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Base<u128> for large_engine::base::Huge}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseBaseU128 : base.Base base.Huge Std.U128
  := {
  RING := ok base.Huge.Insts.Large_engineBaseBaseU128.RING
  BLOCK := ok base.Huge.Insts.Large_engineBaseBaseU128.BLOCK
  coremarkerCopyInst := base.Huge.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := U128.Insts.ZeroizeDefaultIsZeroes
  corecmpPartialEqInst := core.cmp.PartialEqU128
  corefmtDebugInst := core.fmt.DebugU128
  words := base.Huge.Insts.Large_engineBaseBaseU128.words
  add := base.Huge.Insts.Large_engineBaseBaseU128.add
  neg := base.Huge.Insts.Large_engineBaseBaseU128.neg
  mul := base.Huge.Insts.Large_engineBaseBaseU128.mul
  unit := base.Huge.Insts.Large_engineBaseBaseU128.unit
  inverse := base.Huge.Insts.Large_engineBaseBaseU128.inverse
  of := base.Huge.Insts.Large_engineBaseBaseU128.of
  add_scaled := base.Huge.Insts.Large_engineBaseBaseU128.add_scaled
  add_product := base.Huge.Insts.Large_engineBaseBaseU128.add_product
  add_rows := base.Huge.Insts.Large_engineBaseBaseU128.add_rows
  add_high := base.Huge.Insts.Large_engineBaseBaseU128.add_high
  high := base.Huge.Insts.Large_engineBaseBaseU128.high
  put_high := base.Huge.Insts.Large_engineBaseBaseU128.put_high
  fill := base.Huge.Insts.Large_engineBaseBaseU128.fill
  add_lanes := base.Huge.Insts.Large_engineBaseBaseU128.add_lanes
  word := base.Huge.Insts.Large_engineBaseBaseU128.word
  add_bits := base.Huge.Insts.Large_engineBaseBaseU128.add_bits
  get := base.Huge.Insts.Large_engineBaseBaseU128.get
  put := base.Huge.Insts.Large_engineBaseBaseU128.put
  draw := base.Huge.Insts.Large_engineBaseBaseU128.draw
  encode := base.Huge.Insts.Large_engineBaseBaseU128.encode
  decode := base.Huge.Insts.Large_engineBaseBaseU128.decode
}

/-- [large_engine::base::residue_rows]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.residue_rows_loop0_loop0.body
  (first : Std.U64) (second : Std.U64) (block : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 16#usize)
  (b : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize) × (Array Std.U64 16#usize)) ((Array Std.U64 16#usize) × (Array
    Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize block i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_mul i3 first)
    let i5 ← lift (core.num.U64.wrapping_add i1 i4)
    let a1 ← Array.update a i i5
    let i6 ← Array.index_usize b i
    let i7 ← Array.index_usize block i
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← lift (core.num.U64.wrapping_mul i8 second)
    let i10 ← lift (core.num.U64.wrapping_add i6 i9)
    let a2 ← Array.update b i i10
    ok (cont (iter1, a1, a2))

/-- [large_engine::base::residue_rows]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.residue_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 16#usize)
  (b : Array Std.U64 16#usize) (first : Std.U64) (second : Std.U64)
  (block : Array Std.U32 16#usize) :
  Result ((Array Std.U64 16#usize) × (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.residue_rows_loop0_loop0.body first second
      block iter1 a1 b1)
    (iter, a, b)

/-- [large_engine::base::residue_rows]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.residue_rows_loop0.body
  (x : Slice (Array Std.U32 16#usize)) (upper : Slice Std.U64)
  (lower : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 16#usize) (b : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize) × (Array Std.U64 16#usize)) ((Array Std.U64 16#usize) × (Array
    Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some c =>
    let i ← Slice.index_usize upper c
    let i1 ← lift (UScalar.cast .U32 i)
    let first ← lift (UScalar.cast .U64 i1)
    let i2 ← Slice.index_usize lower c
    let i3 ← lift (UScalar.cast .U32 i2)
    let second ← lift (UScalar.cast .U64 i3)
    let block ← Slice.index_usize x c
    let (a1, b1) ←
      base.residue_rows_loop0_loop0 { start := 0#usize, «end» := 16#usize } a b
        first second block
    ok (cont (iter1, a1, b1))

/-- [large_engine::base::residue_rows]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.residue_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 16#usize))
  (a : Array Std.U64 16#usize) (b : Array Std.U64 16#usize)
  (upper : Slice Std.U64) (lower : Slice Std.U64) :
  Result ((Array Std.U64 16#usize) × (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, a1, b1) => base.residue_rows_loop0.body x upper lower iter1 a1
      b1)
    (iter, a, b)

/-- [large_engine::base::residue_rows]: loop body 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.residue_rows_loop1.body
  (a : Array Std.U64 16#usize) (b : Array Std.U64 16#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Array.index_usize a i
    let i3 ← seed_engine.fq.reduce_word i2
    let i4 ← mldsa.ring.add i1 i3
    let out1 ← Slice.update out i i4
    let i5 ← 16#usize + i
    let i6 ← Slice.index_usize out1 i5
    let i7 ← Array.index_usize b i
    let i8 ← seed_engine.fq.reduce_word i7
    let i9 ← mldsa.ring.add i6 i8
    let i10 ← 16#usize + i
    let s ← Slice.update out1 i10 i9
    ok (cont (iter1, s))

/-- [large_engine::base::residue_rows]: loop 2:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.residue_rows_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (a : Array Std.U64 16#usize) (b : Array Std.U64 16#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => base.residue_rows_loop1.body a b iter1 out1)
    (iter, out)

/-- [large_engine::base::residue_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.residue_rows
  (out : Slice Std.U32) (upper : Slice Std.U64) (lower : Slice Std.U64)
  (x : Slice (Array Std.U32 16#usize)) :
  Result (Slice Std.U32)
  := do
  let a := Array.repeat 16#usize 0#u64
  let b := Array.repeat 16#usize 0#u64
  let i := Slice.len x
  let upper1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) upper { «end» := i }
  let i1 := Slice.len x
  let lower1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) lower { «end» := i1 }
  let i2 := Slice.len x
  let (a1, b1) ←
    base.residue_rows_loop0 { start := 0#usize, «end» := i2 } x a b upper1
      lower1
  base.residue_rows_loop1 { start := 0#usize, «end» := 16#usize } out a1 b1

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::decode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.decode_loop.body
  (out : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← mldsa.ring.Q - 1#u32
    let i2 ← Slice.index_usize out i
    let i3 ← lift (core.num.U32.wrapping_sub i1 i2)
    let i4 ← i3 >>> 31#i32
    let over1 ← lift («over» ||| i4)
    ok (cont (iter1, over1))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::decode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.decode_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  («over» : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) =>
      base.Q.Insts.Large_engineBaseBaseU32.decode_loop.body out iter1 over1)
    (iter, «over»)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::decode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.decode
  (b : Slice Std.U8) (out : Slice Std.U32) (count : Std.Usize) (i : Std.Usize)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let (r, out1) ←
    base.Small.Insts.Large_engineBaseBaseU32.decode b out count 23#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let «over» ←
      base.Q.Insts.Large_engineBaseBaseU32.decode_loop
        { start := 0#usize, «end» := count } out1 0#u32
    let i1 ← ct.open core.marker.CopyU32 «over»
    if i1 = 0#u32
    then ok (core.result.Result.Ok (), out1)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, out1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::encode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.encode
  (out : alloc.vec.Vec Std.U8) (x : Slice Std.U32) (count : Std.Usize)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x { «end» := count }
  seed_engine.wire.put_values out s 23#usize

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::draw]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.draw
  (s : mldsa.keccak.Stream) (out : Slice Std.U32) (count : Std.Usize)
  (i : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let (s1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) out
      { «end» := count }
  let (s2, s3) ← seed_engine.hash.residues s s1
  let out1 := index_mut_back s3
  ok (s2, out1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::put]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.put
  (x : Slice Std.U32) (lane : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i ← Slice.index_usize x lane
  let i1 ← lift (UScalar.cast .U32 value)
  let i2 ← mldsa.ring.add i i1
  Slice.update x lane i2

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::get]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.get
  (x : Slice Std.U32) (lane : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize x lane
  ok (UScalar.cast .U64 i)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_lanes]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_lanes_loop.body
  («to» : Std.Usize) (x : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «to» + i
    let i2 ← Slice.index_usize out i1
    let i3 ← «from» + i
    let i4 ← Slice.index_usize x i3
    let i5 ← mldsa.ring.add i2 i4
    let i6 ← «to» + i
    let s ← Slice.update out i6 i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_lanes]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  («to» : Std.Usize) (x : Slice Std.U32) («from» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) =>
      base.Q.Insts.Large_engineBaseBaseU32.add_lanes_loop.body «to» x «from»
      iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_lanes]:
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_lanes
  (out : Slice Std.U32) («to» : Std.Usize) (x : Slice Std.U32)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U32)
  := do
  base.Q.Insts.Large_engineBaseBaseU32.add_lanes_loop
    { start := 0#usize, «end» := len } out «to» x «from»

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::fill]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.fill
  (out : Slice Std.U32) (count : Std.Usize) (value : Std.U64) :
  Result (Slice Std.U32)
  := do
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) out
      { «end» := count }
  let i ← lift (UScalar.cast .U32 value)
  let s1 ← core.slice.Slice.fill core.clone.CloneU32 s i
  ok (index_mut_back s1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_rows
  (out : Slice Std.U32) (rows : ((Slice Std.U64) × (Slice Std.U64)))
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (s, s1) := rows
  let (s2, _) ← core.slice.Slice.as_chunks 16#usize x
  base.residue_rows out s s1 s2

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::BLOCK]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.BLOCK : Std.Usize := 16#usize

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_product]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_product_loop.body
  (x : Slice Std.U32) (y : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← Slice.index_usize y i
    let i4 ← mldsa.ring.mul i2 i3
    let i5 ← mldsa.ring.add i1 i4
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_product]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (x : Slice Std.U32) (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) =>
      base.Q.Insts.Large_engineBaseBaseU32.add_product_loop.body x y iter1
      out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_product]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_product
  (out : Slice Std.U32) (x : Slice Std.U32) (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  base.Q.Insts.Large_engineBaseBaseU32.add_product_loop
    { start := 0#usize, «end» := i } out x y

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_scaled]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_scaled_loop.body
  (x : Slice Std.U32) (a : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U32 a)
    let i4 ← mldsa.ring.mul i2 i3
    let i5 ← mldsa.ring.add i1 i4
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_scaled]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (x : Slice Std.U32) (a : Std.U64) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) =>
      base.Q.Insts.Large_engineBaseBaseU32.add_scaled_loop.body x a iter1 out1)
    (iter, out)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add_scaled]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add_scaled
  (out : Slice Std.U32) (x : Slice Std.U32) (a : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  base.Q.Insts.Large_engineBaseBaseU32.add_scaled_loop
    { start := 0#usize, «end» := i } out x a

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::of]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.of
  (a : Std.U64) : Result Std.U64 := do
  ok a

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::inverse]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.inverse
  (a : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← seed_engine.fq.inverse i
  ok (UScalar.cast .U64 i1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::unit]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.unit (a : Std.U64) : Result Bool := do
  ok (a != 0#u64)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::mul]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.mul
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← lift (UScalar.cast .U32 b)
  let i2 ← mldsa.ring.mul i i1
  ok (UScalar.cast .U64 i2)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::neg]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.neg
  (a : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← mldsa.ring.sub 0#u32 i
  ok (UScalar.cast .U64 i1)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::add]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.add
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← lift (UScalar.cast .U32 b)
  let i2 ← mldsa.ring.add i i1
  ok (UScalar.cast .U64 i2)

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::words]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.words
  (count : Std.Usize) : Result Std.Usize := do
  ok count

/-- [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}::RING]
    Source: 'large-engine/src/base.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32.RING : base.Ring := base.Ring.Q

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Base<u32> for large_engine::base::Q}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.Large_engineBaseBaseU32 : base.Base base.Q Std.U32 := {
  RING := ok base.Q.Insts.Large_engineBaseBaseU32.RING
  BLOCK := ok base.Q.Insts.Large_engineBaseBaseU32.BLOCK
  coremarkerCopyInst := base.Q.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := U32.Insts.ZeroizeDefaultIsZeroes
  corecmpPartialEqInst := core.cmp.PartialEqU32
  corefmtDebugInst := core.fmt.DebugU32
  words := base.Q.Insts.Large_engineBaseBaseU32.words
  add := base.Q.Insts.Large_engineBaseBaseU32.add
  neg := base.Q.Insts.Large_engineBaseBaseU32.neg
  mul := base.Q.Insts.Large_engineBaseBaseU32.mul
  unit := base.Q.Insts.Large_engineBaseBaseU32.unit
  inverse := base.Q.Insts.Large_engineBaseBaseU32.inverse
  of := base.Q.Insts.Large_engineBaseBaseU32.of
  add_scaled := base.Q.Insts.Large_engineBaseBaseU32.add_scaled
  add_product := base.Q.Insts.Large_engineBaseBaseU32.add_product
  add_rows := base.Q.Insts.Large_engineBaseBaseU32.add_rows
  add_high := base.Q.Insts.Large_engineBaseBaseU32.add_high
  high := base.Q.Insts.Large_engineBaseBaseU32.high
  put_high := base.Q.Insts.Large_engineBaseBaseU32.put_high
  fill := base.Q.Insts.Large_engineBaseBaseU32.fill
  add_lanes := base.Q.Insts.Large_engineBaseBaseU32.add_lanes
  word := base.Q.Insts.Large_engineBaseBaseU32.word
  add_bits := base.Q.Insts.Large_engineBaseBaseU32.add_bits
  get := base.Q.Insts.Large_engineBaseBaseU32.get
  put := base.Q.Insts.Large_engineBaseBaseU32.put
  draw := base.Q.Insts.Large_engineBaseBaseU32.draw
  encode := base.Q.Insts.Large_engineBaseBaseU32.encode
  decode := base.Q.Insts.Large_engineBaseBaseU32.decode
}

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Planes<B, Clause1_Word>}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.Insts.CoreCloneClone.clone
  {B : Type} {Clause1_Word : Type} (corecloneCloneInst : core.clone.Clone B)
  (BaseInst : base.Base B Clause1_Word) (corecloneCloneInst1 : core.clone.Clone
  Clause1_Word) (self : base.Planes B Clause1_Word) :
  Result (base.Planes B Clause1_Word)
  := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.planes)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.count)
  let v ← alloc.vec.CloneVec.clone corecloneCloneInst1 self.data
  ok { planes := i, count := i1, data := v }

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Planes<B, Clause1_Word>}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Planes.Insts.CoreCloneClone {B : Type} {Clause1_Word : Type}
  (corecloneCloneInst : core.clone.Clone B) (BaseInst : base.Base B
  Clause1_Word) (corecloneCloneInst1 : core.clone.Clone Clause1_Word) :
  core.clone.Clone (base.Planes B Clause1_Word) := {
  clone := base.Planes.Insts.CoreCloneClone.clone corecloneCloneInst BaseInst
    corecloneCloneInst1
}

/-- [large_engine::base::{impl core::ops::drop::Drop for large_engine::base::Planes<B, Clause0_Word>}::drop]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.Insts.CoreOpsDropDrop.drop
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BaseInst.zeroizeDefaultIsZeroesInst) self.data
  ok { self with data := v }

/-- Trait implementation: [large_engine::base::{impl core::ops::drop::Drop for large_engine::base::Planes<B, Clause0_Word>}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Planes.Insts.CoreOpsDropDrop {B : Type} {Clause0_Word : Type}
  (BaseInst : base.Base B Clause0_Word) : core.ops.drop.Drop (base.Planes B
  Clause0_Word) := {
  drop := base.Planes.Insts.CoreOpsDropDrop.drop BaseInst
}

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::new]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.new
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (planes : Std.Usize) (count : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  let t ← BaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← BaseInst.words count
  let i1 ← planes * i
  let v ←
    alloc.vec.from_elem
      BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst t i1
  ok { planes, count, data := v }

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::words]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.words
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) :
  Result Std.Usize
  := do
  BaseInst.words self.count

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::plane]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.plane
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) (c : Std.Usize) :
  Result (Slice Clause0_Word)
  := do
  let w ← base.Planes.words BaseInst self
  let i ← c * w
  let i1 ← c + 1#usize
  let i2 ← i1 * w
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Clause0_Word)
    self.data { start := i, «end» := i2 }

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::plane_mut]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.plane_mut
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) (c : Std.Usize) :
  Result ((Slice Clause0_Word) × (Slice Clause0_Word → base.Planes B
    Clause0_Word))
  := do
  let w ← base.Planes.words BaseInst self
  let i ← c * w
  let i1 ← c + 1#usize
  let i2 ← i1 * w
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Clause0_Word) self.data { start := i, «end» := i2 }
  let back := fun s1 => let v := index_mut_back s1
                        { self with data := v }
  ok (s, back)

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::add_scaled]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.add_scaled
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) (x : base.Planes B Clause0_Word)
  (a : Std.U64) :
  Result (base.Planes B Clause0_Word)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.data)
  let s1 := alloc.vec.Vec.deref x.data
  let s2 ← BaseInst.add_scaled s s1 a
  let v := deref_mut_back s2
  ok { self with data := v }

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::add_at]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Planes.add_at_loop.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  («to» : Std.Usize) (x : base.Planes B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let (s, plane_mut_back) ← base.Planes.plane_mut BaseInst self c
    let s1 ← base.Planes.plane BaseInst x c
    let s2 ← BaseInst.add_lanes s «to» s1 0#usize x.count
    let self1 := plane_mut_back s2
    ok (cont (iter1, self1))

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::add_at]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Planes.add_at_loop
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : base.Planes B Clause0_Word)
  («to» : Std.Usize) (x : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, self1) => base.Planes.add_at_loop.body BaseInst «to» x iter1
      self1)
    (iter, self)

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::add_at]:
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Planes.add_at
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) («to» : Std.Usize)
  (x : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  base.Planes.add_at_loop BaseInst { start := 0#usize, «end» := self.planes }
    self «to» x

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::rows]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.rows
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) («from» : Std.Usize) (len : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  let w ← base.Planes.words BaseInst self
  let i ← «from» * w
  let i1 ← «from» + len
  let i2 ← i1 * w
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      Clause0_Word) self.data { start := i, «end» := i2 }
  let v ←
    alloc.slice.Slice.to_vec
      BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst s
  ok { self with planes := len, data := v }

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::part]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Planes.part_loop.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, plane_mut_back) ← base.Planes.plane_mut BaseInst out c
    let s1 ←
      base.Planes.plane BaseInst { planes := i, count := i1, data := v } c
    let s2 ← BaseInst.add_lanes s 0#usize s1 «from» len
    let out1 := plane_mut_back s2
    ok (cont (iter1, out1))

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::part]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Planes.part_loop
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) («from» : Std.Usize) (len : Std.Usize)
  (out : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => base.Planes.part_loop.body BaseInst i i1 v «from» len
      iter1 out1)
    (iter, out)

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::part]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.part
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) («from» : Std.Usize) (len : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  let out ← base.Planes.new BaseInst self.planes len
  base.Planes.part_loop BaseInst { start := 0#usize, «end» := self.planes }
    self.planes self.count self.data «from» len out

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::encode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Planes.encode_loop.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let s ←
      base.Planes.plane BaseInst { planes := i, count := i1, data := v } c
    let out1 ← BaseInst.encode out s i1 bits
    ok (cont (iter1, out1))

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::encode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Planes.encode_loop
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (out : alloc.vec.Vec Std.U8)
  (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => base.Planes.encode_loop.body BaseInst i i1 v bits
      iter1 out1)
    (iter, out)

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::encode]:
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Planes.encode
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Planes B Clause0_Word) (out : alloc.vec.Vec Std.U8)
  (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  base.Planes.encode_loop BaseInst { start := 0#usize, «end» := self.planes }
    self.planes self.count self.data out bits

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::decode]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Planes.decode_loop.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (b : Slice Std.U8) (count : Std.Usize) (bits : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word)
  (read : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × (core.result.Result Unit seed_engine.Abort)) ((base.Planes
    B Clause0_Word) × (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, read))
  | some c =>
    let b1 ← core.result.Result.is_ok read
    if b1
    then
      let i ← c * each
      let i1 ← c + 1#usize
      let i2 ← i1 * each
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i, «end» := i2 }
      let (s1, plane_mut_back) ← base.Planes.plane_mut BaseInst out c
      let (read1, s2) ← BaseInst.decode s s1 count bits
      let out1 := plane_mut_back s2
      ok (cont (iter1, out1, read1))
    else ok (cont (iter1, out, read))

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::decode]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Planes.decode_loop
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (count : Std.Usize) (bits : Std.Usize) (out : base.Planes B Clause0_Word)
  (each : Std.Usize) (read : core.result.Result Unit seed_engine.Abort) :
  Result ((base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, read1) => base.Planes.decode_loop.body BaseInst b count
      bits each iter1 out1 read1)
    (iter, out, read)

/-- [large_engine::base::{large_engine::base::Planes<B, Clause0_Word>}::decode]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Planes.decode
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (b : Slice Std.U8) (planes : Std.Usize) (count : Std.Usize)
  (bits : Std.Usize) :
  Result (core.result.Result (base.Planes B Clause0_Word) seed_engine.Abort)
  := do
  let out ← base.Planes.new BaseInst planes count
  let each ← seed_engine.wire.bytes count bits
  let i := Slice.len b
  let i1 ← planes * each
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let (out1, read) ←
      base.Planes.decode_loop BaseInst { start := 0#usize, «end» := planes } b
        count bits out each (core.result.Result.Ok ())
    let cf ← core.result.Result.Insts.CoreOpsTry.branch read
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (base.Planes B Clause0_Word) (core.convert.FromSame seed_engine.Abort)
        residual

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Matrix}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.Insts.CoreCloneClone.clone
  (self : base.Matrix) : Result base.Matrix := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.rows)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.cols)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.at
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.high
  ok { rows := i, cols := i1, «at» := v, high := v1 }

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Matrix}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Matrix.Insts.CoreCloneClone : core.clone.Clone base.Matrix := {
  clone := base.Matrix.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::base::{impl core::marker::StructuralPartialEq for large_engine::base::Matrix}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Matrix.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq base.Matrix := {
}

/-- [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Matrix> for large_engine::base::Matrix}::eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.Insts.CoreCmpPartialEqMatrix.eq
  (self : base.Matrix) (other : base.Matrix) : Result Bool := do
  if self.rows = other.rows
  then
    if self.cols = other.cols
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64 self.at
          other.at
      if b
      then
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64 self.high
          other.high
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::base::{impl core::cmp::PartialEq<large_engine::base::Matrix> for large_engine::base::Matrix}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
impl_def base.Matrix.Insts.CoreCmpPartialEqMatrix : core.cmp.PartialEq
  base.Matrix base.Matrix := {
  eq := base.Matrix.Insts.CoreCmpPartialEqMatrix.eq
  ne := core.cmp.PartialEq.ne.trait_default
    base.Matrix.Insts.CoreCmpPartialEqMatrix
}

/-- [large_engine::base::{impl core::cmp::Eq for large_engine::base::Matrix}::assert_fields_are_eq]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.Insts.CoreCmpEq.assert_fields_are_eq
  (self : base.Matrix) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::base::{impl core::cmp::Eq for large_engine::base::Matrix}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Matrix.Insts.CoreCmpEq : core.cmp.Eq base.Matrix := {
  partialEqInst := base.Matrix.Insts.CoreCmpPartialEqMatrix
  assert_fields_are_eq := base.Matrix.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::base::{large_engine::base::Matrix}::new]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.new
  (rows : Std.Usize) (cols : Std.Usize) : Result base.Matrix := do
  let i ← rows * cols
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  ok { rows, cols, «at» := v, high := (alloc.vec.Vec.new Std.U64) }

/-- [large_engine::base::{large_engine::base::Matrix}::row]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.row
  (self : base.Matrix) (r : Std.Usize) : Result (Slice Std.U64) := do
  let i ← r * self.cols
  let i1 ← r + 1#usize
  let i2 ← i1 * self.cols
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
    self.at { start := i, «end» := i2 }

/-- [large_engine::base::{large_engine::base::Matrix}::keep]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.keep
  (self : base.Matrix) (rows : Std.Usize) : Result base.Matrix := do
  let i ← rows * self.cols
  let v ← alloc.vec.Vec.truncate Global self.at i
  let i1 ← rows * self.cols
  let v1 ← alloc.vec.Vec.truncate Global self.high i1
  ok { self with rows, «at» := v, high := v1 }

/-- [large_engine::base::cut]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.cut_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (size : Std.Usize)
  (x : Slice W) (w : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some c =>
    let i ← c * size
    let i1 ← c * size
    let i2 ← i1 + len
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice W) blocks
        { start := i, «end» := i2 }
    let i3 ← c * w
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice W) x { start := i3 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice W) s1 { «end» := len }
    let s3 ← core.slice.Slice.copy_from_slice coremarkerCopyInst s s2
    let blocks1 := index_mut_back s3
    ok (cont (iter1, blocks1))

/-- [large_engine::base::cut]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.cut_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice W) (size : Std.Usize)
  (x : Slice W) (w : Std.Usize) (len : Std.Usize) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, blocks1) => base.cut_loop.body coremarkerCopyInst size x w len
      iter1 blocks1)
    (iter, blocks)

/-- [large_engine::base::cut]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.cut
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (blocks : Slice W)
  (size : Std.Usize) (x : Slice W) (w : Std.Usize) (len : Std.Usize) :
  Result (Slice W)
  := do
  let i := Slice.len blocks
  let i1 ← i / size
  base.cut_loop coremarkerCopyInst { start := 0#usize, «end» := i1 } blocks
    size x w len

/-- [large_engine::base::{large_engine::base::Matrix}::apply]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Matrix.apply_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (c : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (high : alloc.vec.Vec Std.U64) (w : Std.Usize) (size : Std.Usize)
  (block : alloc.vec.Vec Clause0_Word) (first : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Clause0_Word)
  (pair : alloc.vec.Vec Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Word) × (alloc.vec.Vec Clause0_Word)) ((alloc.vec.Vec Clause0_Word)
    × (alloc.vec.Vec Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, pair))
  | some h =>
    let r ← 2#usize * h
    let i1 ← 2#usize * h
    let i2 ← i1 + 1#usize
    let i3 ← i - 1#usize
    let next ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i3
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Clause0_Word) pair { «end» := len }
    let i4 ← r * w
    let i5 ← i4 + first
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Clause0_Word) v1 { start := i5 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Clause0_Word) s1
        { «end» := len }
    let s3 ←
      core.slice.Slice.copy_from_slice
        BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s s2
    let pair1 := index_mut_back s3
    let i6 ← size + len
    let (s4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Word) pair1 { start := size, «end» := i6 }
    let i7 ← next * w
    let i8 ← i7 + first
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Clause0_Word) v1 { start := i8 }
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Clause0_Word) s5
        { «end» := len }
    let s7 ←
      core.slice.Slice.copy_from_slice
        BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s4 s6
    let pair2 := index_mut_back1 s7
    let (s8, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pair2)
    let s9 ← base.Matrix.row { rows := i, cols := c, «at» := v, high } r
    let s10 ← base.Matrix.row { rows := i, cols := c, «at» := v, high } next
    let s11 := alloc.vec.Vec.deref block
    let s12 ← BaseInst.add_rows s8 (s9, s10) s11
    let b ← alloc.vec.Vec.is_empty Global high
    let pair3 ←
      if b
      then ok (deref_mut_back s12)
      else
        do
        let pair4 := deref_mut_back s12
        let (s13, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut pair4)
        let i9 ← r * c
        let i10 ← r + 1#usize
        let i11 ← i10 * c
        let s14 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U64) high { start := i9, «end» := i11 }
        let i12 ← next * c
        let i13 ← next + 1#usize
        let i14 ← i13 * c
        let s15 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U64) high { start := i12, «end» := i14 }
        let s16 := alloc.vec.Vec.deref block
        let s17 ← BaseInst.add_high s13 (s14, s15) s16
        ok (deref_mut_back1 s17)
    let i9 ← r * w
    let i10 ← i9 + first
    let (s13, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Clause0_Word) v1 { start := i10 }
    let (s14, index_mut_back3) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Clause0_Word) s13
        { «end» := len }
    let s15 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Clause0_Word) pair3 { «end» := len }
    let s16 ←
      core.slice.Slice.copy_from_slice
        BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s14 s15
    let s17 := index_mut_back3 s16
    let v2 := index_mut_back2 s17
    let i11 ← next * w
    let i12 ← i11 + first
    let (s18, index_mut_back4) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Clause0_Word) v2 { start := i12 }
    let (s19, index_mut_back5) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Clause0_Word) s18
        { «end» := len }
    let i13 ← size + len
    let s20 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Word) pair3 { start := size, «end» := i13 }
    let s21 ←
      core.slice.Slice.copy_from_slice
        BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s19 s20
    let s22 := index_mut_back5 s21
    let v3 := index_mut_back4 s22
    ok (cont (iter1, v3, pair3))

/-- [large_engine::base::{large_engine::base::Matrix}::apply]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Matrix.apply_loop0_loop0
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (c : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (high : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Clause0_Word) (w : Std.Usize) (size : Std.Usize)
  (block : alloc.vec.Vec Clause0_Word) (pair : alloc.vec.Vec Clause0_Word)
  (first : Std.Usize) (len : Std.Usize) :
  Result ((alloc.vec.Vec Clause0_Word) × (alloc.vec.Vec Clause0_Word))
  := do
  loop
    (fun (iter1, v2, pair1) => base.Matrix.apply_loop0_loop0.body BaseInst i c
      v high w size block first len iter1 v2 pair1)
    (iter, v1, pair)

/-- [large_engine::base::{large_engine::base::Matrix}::apply]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Matrix.apply_loop0.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (c : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (high : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Clause0_Word)
  (w : Std.Usize) (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec Clause0_Word) (block : alloc.vec.Vec Clause0_Word)
  (pair : alloc.vec.Vec Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Word) × (alloc.vec.Vec Clause0_Word) × (alloc.vec.Vec
    Clause0_Word)) ((alloc.vec.Vec Clause0_Word) × (alloc.vec.Vec Clause0_Word)
    × (alloc.vec.Vec Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v2, block, pair))
  | some b =>
    let first ← size * b
    let i1 ← size * b
    let i2 ← w - i1
    let len ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize size i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut block)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Clause0_Word) v1 { start := first }
    let s2 ←
      base.cut BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s size s1
        w len
    let i3 ← core.num.Usize.div_ceil i 2#usize
    let block1 := deref_mut_back s2
    let (v3, pair1) ←
      base.Matrix.apply_loop0_loop0 BaseInst { start := 0#usize, «end» := i3 }
        i c v high v2 w size block1 pair first len
    ok (cont (iter1, v3, block1, pair1))

/-- [large_engine::base::{large_engine::base::Matrix}::apply]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Matrix.apply_loop0
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (c : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (high : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Clause0_Word) (v2 : alloc.vec.Vec Clause0_Word)
  (w : Std.Usize) (size : Std.Usize) (block : alloc.vec.Vec Clause0_Word)
  (pair : alloc.vec.Vec Clause0_Word) :
  Result ((alloc.vec.Vec Clause0_Word) × (alloc.vec.Vec Clause0_Word) ×
    (alloc.vec.Vec Clause0_Word))
  := do
  loop
    (fun (iter1, v3, block1, pair1) => base.Matrix.apply_loop0.body BaseInst i
      c v high v1 w size iter1 v3 block1 pair1)
    (iter, v2, block, pair)

/-- [large_engine::base::{large_engine::base::Matrix}::apply]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.apply
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Matrix) (x : base.Planes B Clause0_Word)
  (out : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  massert (x.planes = self.cols)
  massert (out.planes = self.rows)
  massert (x.count = out.count)
  let w ← base.Planes.words BaseInst x
  let size ← BaseInst.BLOCK
  let t ← BaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← self.cols * size
  let block ←
    alloc.vec.from_elem
      BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst t i
  let t1 ← BaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i1 ← 2#usize * size
  let pair ←
    alloc.vec.from_elem
      BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst t1 i1
  let i2 ←
    if self.cols = 0#usize
    then ok 0#usize
    else core.num.Usize.div_ceil w size
  let (v, block1, pair1) ←
    base.Matrix.apply_loop0 BaseInst { start := 0#usize, «end» := i2 }
      self.rows self.cols self.at self.high x.data out.data w size block pair
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BaseInst.zeroizeDefaultIsZeroesInst) block1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BaseInst.zeroizeDefaultIsZeroesInst) pair1
  ok { out with data := v }

/-- [large_engine::base::{large_engine::base::Matrix}::times]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.times
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Matrix) (x : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  let out ← base.Planes.new BaseInst self.rows x.count
  base.Matrix.apply BaseInst self x out

/-- [large_engine::base::add_row]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.add_row_loop.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (n : Std.Usize) (r : Std.Usize) (c : Std.Usize) («by» : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some k =>
    let i ← r * n
    let i1 ← i + k
    let i2 ← Slice.index_usize a i1
    let i3 ← c * n
    let i4 ← i3 + k
    let i5 ← Slice.index_usize a i4
    let i6 ← BaseInst.mul «by» i5
    let i7 ← BaseInst.add i2 i6
    let i8 ← r * n
    let i9 ← i8 + k
    let s ← Slice.update a i9 i7
    ok (cont (iter1, s))

/-- [large_engine::base::add_row]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.add_row_loop
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) (n : Std.Usize)
  (r : Std.Usize) (c : Std.Usize) («by» : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => base.add_row_loop.body BaseInst n r c «by» iter1 a1)
    (iter, a)

/-- [large_engine::base::add_row]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.add_row
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (a : Slice Std.U64) (n : Std.Usize) (p : (Std.Usize × Std.Usize))
  («by» : Std.U64) :
  Result (Slice Std.U64)
  := do
  let (r, c) := p
  base.add_row_loop BaseInst { start := 0#usize, «end» := n } a n r c «by»

/-- [large_engine::base::bring]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.bring_loop.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (n : Std.Usize) (c : Std.Usize) (pivot : Std.Usize) («by» : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some k =>
    let i ← pivot * n
    let i1 ← i + k
    let x ← Slice.index_usize a i1
    let i2 ← c * n
    let i3 ← i2 + k
    let i4 ← Slice.index_usize a i3
    let i5 ← pivot * n
    let i6 ← i5 + k
    let a1 ← Slice.update a i6 i4
    let i7 ← BaseInst.mul x «by»
    let i8 ← c * n
    let i9 ← i8 + k
    let s ← Slice.update a1 i9 i7
    ok (cont (iter1, s))

/-- [large_engine::base::bring]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.bring_loop
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) (n : Std.Usize)
  (c : Std.Usize) (pivot : Std.Usize) («by» : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => base.bring_loop.body BaseInst n c pivot «by» iter1 a1)
    (iter, a)

/-- [large_engine::base::bring]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.bring
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (a : Slice Std.U64) (n : Std.Usize) (p : (Std.Usize × Std.Usize))
  («by» : Std.U64) :
  Result (Slice Std.U64)
  := do
  let (c, pivot) := p
  base.bring_loop BaseInst { start := 0#usize, «end» := n } a n c pivot «by»

/-- [large_engine::base::eliminate]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.eliminate_loop0.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (a : Slice Std.U64) (n : Std.Usize) (c : Std.Usize) (pivot : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if pivot < n
  then
    let i ← pivot * n
    let i1 ← i + c
    let i2 ← Slice.index_usize a i1
    let b ← BaseInst.unit i2
    if b
    then ok (done pivot)
    else let pivot1 ← pivot + 1#usize
         ok (cont pivot1)
  else ok (done pivot)

/-- [large_engine::base::eliminate]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.eliminate_loop0
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (a : Slice Std.U64) (n : Std.Usize) (c : Std.Usize) (pivot : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun pivot1 => base.eliminate_loop0.body BaseInst a n c pivot1)
    pivot

/-- [large_engine::base::eliminate]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.eliminate_loop1.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (n : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, out))
  | some r =>
    let i ← r * n
    let i1 ← i + c
    let i2 ← Slice.index_usize a i1
    let factor ← BaseInst.neg i2
    if r != c
    then
      if factor != 0#u64
      then
        let a1 ← base.add_row BaseInst a n (r, c) factor
        let out1 ← base.add_row BaseInst out n (r, c) factor
        ok (cont (iter1, a1, out1))
      else ok (cont (iter1, a, out))
    else ok (cont (iter1, a, out))

/-- [large_engine::base::eliminate]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.eliminate_loop1
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (out : Slice Std.U64) (n : Std.Usize) (c : Std.Usize) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, a1, out1) => base.eliminate_loop1.body BaseInst n c iter1 a1
      out1)
    (iter, a, out)

/-- [large_engine::base::eliminate]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.eliminate
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (a : Slice Std.U64) (out : Slice Std.U64) (n : Std.Usize) (c : Std.Usize) :
  Result (Bool × (Slice Std.U64) × (Slice Std.U64))
  := do
  let pivot ← base.eliminate_loop0 BaseInst a n c c
  if pivot = n
  then ok (false, a, out)
  else
    let i ← pivot * n
    let i1 ← i + c
    let i2 ← Slice.index_usize a i1
    let «by» ← BaseInst.inverse i2
    let a1 ← base.bring BaseInst a n (c, pivot) «by»
    let out1 ← base.bring BaseInst out n (c, pivot) «by»
    let (a2, out2) ←
      base.eliminate_loop1 BaseInst { start := 0#usize, «end» := n } a1 out1 n
        c
    ok (true, a2, out2)

/-- [large_engine::base::{large_engine::base::Matrix}::inverse]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Matrix.inverse_loop0.body
  (self : base.Matrix) (iter : core.ops.range.Range Std.Usize)
  (out : base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix)
    base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i * self.rows
    let i2 ← i1 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.at i2
    let v := index_mut_back 1#u64
    ok (cont (iter1, { out with «at» := v }))

/-- [large_engine::base::{large_engine::base::Matrix}::inverse]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Matrix.inverse_loop0
  (self : base.Matrix) (iter : core.ops.range.Range Std.Usize)
  (out : base.Matrix) :
  Result base.Matrix
  := do
  loop
    (fun (iter1, out1) => base.Matrix.inverse_loop0.body self iter1 out1)
    (iter, out)

/-- [large_engine::base::{large_engine::base::Matrix}::inverse]: loop body 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.Matrix.inverse_loop1.body
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Matrix) (iter : core.ops.range.Range Std.Usize)
  (a : base.Matrix) (out : base.Matrix) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix ×
    base.Matrix × Bool) (base.Matrix × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some c =>
    if good
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a.at)
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out.at)
      let (good1, s2, s3) ← base.eliminate BaseInst s s1 self.rows c
      let v := deref_mut_back1 s3
      let v1 := deref_mut_back s2
      ok (cont (iter1, { a with «at» := v1 }, { out with «at» := v }, good1))
    else ok (cont (iter1, a, out, false))

/-- [large_engine::base::{large_engine::base::Matrix}::inverse]: loop 1:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.Matrix.inverse_loop1
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Matrix) (iter : core.ops.range.Range Std.Usize)
  (a : base.Matrix) (out : base.Matrix) (good : Bool) :
  Result (base.Matrix × Bool)
  := do
  loop
    (fun (iter1, a1, out1, good1) => base.Matrix.inverse_loop1.body BaseInst
      self iter1 a1 out1 good1)
    (iter, a, out, good)

/-- [large_engine::base::{large_engine::base::Matrix}::inverse]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Matrix.inverse
  {B : Type} {Clause0_Word : Type} (BaseInst : base.Base B Clause0_Word)
  (self : base.Matrix) :
  Result (Option base.Matrix)
  := do
  let a ← base.Matrix.Insts.CoreCloneClone.clone self
  let out ← base.Matrix.new self.rows self.rows
  let out1 ←
    base.Matrix.inverse_loop0 self { start := 0#usize, «end» := self.rows } out
  let (out2, good) ←
    base.Matrix.inverse_loop1 BaseInst self
      { start := 0#usize, «end» := self.rows } a out1 true
  if good
  then ok (some out2)
  else ok none

/-- [large_engine::base::{impl core::clone::Clone for large_engine::base::Data}::clone]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Data.Insts.CoreCloneClone.clone
  (self : base.Data) : Result base.Data := do
  match self with
  | base.Data.None => ok base.Data.None
  | base.Data.Bit __self_0 =>
    let p ←
      base.Planes.Insts.CoreCloneClone.clone base.Bit.Insts.CoreCloneClone
        base.Bit.Insts.Large_engineBaseBaseU64 core.clone.CloneU64 __self_0
    ok (base.Data.Bit p)
  | base.Data.Small __self_0 =>
    let p ←
      base.Planes.Insts.CoreCloneClone.clone base.Small.Insts.CoreCloneClone
        base.Small.Insts.Large_engineBaseBaseU32 core.clone.CloneU32 __self_0
    ok (base.Data.Small p)
  | base.Data.Wide __self_0 =>
    let p ←
      base.Planes.Insts.CoreCloneClone.clone base.Wide.Insts.CoreCloneClone
        base.Wide.Insts.Large_engineBaseBaseU64 core.clone.CloneU64 __self_0
    ok (base.Data.Wide p)
  | base.Data.Q __self_0 =>
    let p ←
      base.Planes.Insts.CoreCloneClone.clone base.Q.Insts.CoreCloneClone
        base.Q.Insts.Large_engineBaseBaseU32 core.clone.CloneU32 __self_0
    ok (base.Data.Q p)
  | base.Data.Huge __self_0 =>
    let p ←
      base.Planes.Insts.CoreCloneClone.clone base.Huge.Insts.CoreCloneClone
        base.Huge.Insts.Large_engineBaseBaseU128 core.clone.CloneU128 __self_0
    ok (base.Data.Huge p)

/-- Trait implementation: [large_engine::base::{impl core::clone::Clone for large_engine::base::Data}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Data.Insts.CoreCloneClone : core.clone.Clone base.Data := {
  clone := base.Data.Insts.CoreCloneClone.clone
}

/-- [large_engine::base::cut_huge]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.cut_huge_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← core.num.U128.MAX >>> 24#i32
    let i2 ← Slice.index_usize x i
    let i3 ← lift (i2 &&& i1)
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [large_engine::base::cut_huge]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.cut_huge_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, x1) => base.cut_huge_loop.body iter1 x1)
    (iter, x)

/-- [large_engine::base::cut_huge]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.cut_huge (x : Slice Std.U128) : Result (Slice Std.U128) := do
  let i := Slice.len x
  base.cut_huge_loop { start := 0#usize, «end» := i } x

/-- [large_engine::base::cut_small]: loop body 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop_body]
def _root_.large_engine.base.cut_small_loop.body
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
    let i2 ← lift (i1 &&& 131071#u32)
    let s ← Slice.update x i i2
    ok (cont (iter1, s))

/-- [large_engine::base::cut_small]: loop 0:
    Source: 'large-engine/src/base.rs' -/
@[rust_loop]
def _root_.large_engine.base.cut_small_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => base.cut_small_loop.body iter1 x1)
    (iter, x)

/-- [large_engine::base::cut_small]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.cut_small (x : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len x
  base.cut_small_loop { start := 0#usize, «end» := i } x

/-- [large_engine::base::{large_engine::base::Data}::cut]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Data.cut (self : base.Data) : Result base.Data := do
  match self with
  | base.Data.None => ok base.Data.None
  | base.Data.Bit _ => ok self
  | base.Data.Small x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x.data)
    let s1 ← base.cut_small s
    let v := deref_mut_back s1
    ok (base.Data.Small { x with data := v })
  | base.Data.Wide _ => ok self
  | base.Data.Q _ => ok self
  | base.Data.Huge x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x.data)
    let s1 ← base.cut_huge s
    let v := deref_mut_back s1
    ok (base.Data.Huge { x with data := v })

/-- [large_engine::base::{impl large_engine::base::Held<u64> for large_engine::base::Bit}::hold]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseHeldU64.hold
  (x : base.Planes base.Bit Std.U64) : Result base.Data := do
  ok (base.Data.Bit x)

/-- [large_engine::base::{impl large_engine::base::Held<u64> for large_engine::base::Bit}::view]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Bit.Insts.Large_engineBaseHeldU64.view
  (x : base.Data) : Result (Option (base.Planes base.Bit Std.U64)) := do
  match x with
  | base.Data.None => ok none
  | base.Data.Bit x1 => ok (some x1)
  | base.Data.Small _ => ok none
  | base.Data.Wide _ => ok none
  | base.Data.Q _ => ok none
  | base.Data.Huge _ => ok none

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Held<u64> for large_engine::base::Bit}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit.Insts.Large_engineBaseHeldU64 : base.Held base.Bit Std.U64 := {
  BaseInst := base.Bit.Insts.Large_engineBaseBaseU64
  view := base.Bit.Insts.Large_engineBaseHeldU64.view
  hold := base.Bit.Insts.Large_engineBaseHeldU64.hold
}

/-- [large_engine::base::{impl large_engine::base::Held<u32> for large_engine::base::Small}::hold]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseHeldU32.hold
  (x : base.Planes base.Small Std.U32) : Result base.Data := do
  ok (base.Data.Small x)

/-- [large_engine::base::{impl large_engine::base::Held<u32> for large_engine::base::Small}::view]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Small.Insts.Large_engineBaseHeldU32.view
  (x : base.Data) : Result (Option (base.Planes base.Small Std.U32)) := do
  match x with
  | base.Data.None => ok none
  | base.Data.Bit _ => ok none
  | base.Data.Small x1 => ok (some x1)
  | base.Data.Wide _ => ok none
  | base.Data.Q _ => ok none
  | base.Data.Huge _ => ok none

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Held<u32> for large_engine::base::Small}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Small.Insts.Large_engineBaseHeldU32 : base.Held base.Small Std.U32
  := {
  BaseInst := base.Small.Insts.Large_engineBaseBaseU32
  view := base.Small.Insts.Large_engineBaseHeldU32.view
  hold := base.Small.Insts.Large_engineBaseHeldU32.hold
}

/-- [large_engine::base::{impl large_engine::base::Held<u64> for large_engine::base::Wide}::hold]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseHeldU64.hold
  (x : base.Planes base.Wide Std.U64) : Result base.Data := do
  ok (base.Data.Wide x)

/-- [large_engine::base::{impl large_engine::base::Held<u64> for large_engine::base::Wide}::view]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Wide.Insts.Large_engineBaseHeldU64.view
  (x : base.Data) : Result (Option (base.Planes base.Wide Std.U64)) := do
  match x with
  | base.Data.None => ok none
  | base.Data.Bit _ => ok none
  | base.Data.Small _ => ok none
  | base.Data.Wide x1 => ok (some x1)
  | base.Data.Q _ => ok none
  | base.Data.Huge _ => ok none

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Held<u64> for large_engine::base::Wide}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Wide.Insts.Large_engineBaseHeldU64 : base.Held base.Wide Std.U64 := {
  BaseInst := base.Wide.Insts.Large_engineBaseBaseU64
  view := base.Wide.Insts.Large_engineBaseHeldU64.view
  hold := base.Wide.Insts.Large_engineBaseHeldU64.hold
}

/-- [large_engine::base::{impl large_engine::base::Held<u32> for large_engine::base::Q}::hold]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseHeldU32.hold
  (x : base.Planes base.Q Std.U32) : Result base.Data := do
  ok (base.Data.Q x)

/-- [large_engine::base::{impl large_engine::base::Held<u32> for large_engine::base::Q}::view]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Q.Insts.Large_engineBaseHeldU32.view
  (x : base.Data) : Result (Option (base.Planes base.Q Std.U32)) := do
  match x with
  | base.Data.None => ok none
  | base.Data.Bit _ => ok none
  | base.Data.Small _ => ok none
  | base.Data.Wide _ => ok none
  | base.Data.Q x1 => ok (some x1)
  | base.Data.Huge _ => ok none

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Held<u32> for large_engine::base::Q}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q.Insts.Large_engineBaseHeldU32 : base.Held base.Q Std.U32 := {
  BaseInst := base.Q.Insts.Large_engineBaseBaseU32
  view := base.Q.Insts.Large_engineBaseHeldU32.view
  hold := base.Q.Insts.Large_engineBaseHeldU32.hold
}

/-- [large_engine::base::{impl large_engine::base::Held<u128> for large_engine::base::Huge}::hold]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseHeldU128.hold
  (x : base.Planes base.Huge Std.U128) : Result base.Data := do
  ok (base.Data.Huge x)

/-- [large_engine::base::{impl large_engine::base::Held<u128> for large_engine::base::Huge}::view]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.Huge.Insts.Large_engineBaseHeldU128.view
  (x : base.Data) : Result (Option (base.Planes base.Huge Std.U128)) := do
  match x with
  | base.Data.None => ok none
  | base.Data.Bit _ => ok none
  | base.Data.Small _ => ok none
  | base.Data.Wide _ => ok none
  | base.Data.Q _ => ok none
  | base.Data.Huge x1 => ok (some x1)

/-- Trait implementation: [large_engine::base::{impl large_engine::base::Held<u128> for large_engine::base::Huge}]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge.Insts.Large_engineBaseHeldU128 : base.Held base.Huge Std.U128
  := {
  BaseInst := base.Huge.Insts.Large_engineBaseBaseU128
  view := base.Huge.Insts.Large_engineBaseHeldU128.view
  hold := base.Huge.Insts.Large_engineBaseHeldU128.hold
}

/-- [large_engine::base::seen]:
    Source: 'large-engine/src/base.rs' -/
def _root_.large_engine.base.seen
  {B : Type} {Clause0_Clause0_Word : Type} (HeldInst : base.Held B
  Clause0_Clause0_Word) (x : base.Data) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let o ← HeldInst.view x
  core.option.Option.expect o (Rust.toStr "points of this ring")

end large_engine
