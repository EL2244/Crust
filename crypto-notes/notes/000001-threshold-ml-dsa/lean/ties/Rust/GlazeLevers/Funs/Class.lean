-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLevers.Types
import Rust.GlazeLevers.Models
import Rust.GlazeLevers.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::class::{impl core::clone::Clone for glaze_lasting_levers::class::Class}::clone]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.Class.Insts.CoreCloneClone.clone
  (self : class.Class) : Result class.Class := do
  ok self

/-- Trait implementation: [glaze_lasting_levers::class::{impl core::clone::Clone for glaze_lasting_levers::class::Class}]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.class.Class.Insts.CoreCloneClone : core.clone.Clone class.Class := {
  clone := class.Class.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_levers::class::{impl core::marker::Copy for glaze_lasting_levers::class::Class}]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.class.Class.Insts.CoreMarkerCopy : core.marker.Copy class.Class := {
  cloneInst := class.Class.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_levers::class::{impl core::marker::StructuralPartialEq for glaze_lasting_levers::class::Class}]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.class.Class.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq class.Class := {
}

/-- [glaze_lasting_levers::class::{impl core::cmp::PartialEq<glaze_lasting_levers::class::Class> for glaze_lasting_levers::class::Class}::eq]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.Class.Insts.CoreCmpPartialEqClass.eq
  (self : class.Class) (other : class.Class) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_lasting_levers::class::{impl core::cmp::PartialEq<glaze_lasting_levers::class::Class> for glaze_lasting_levers::class::Class}]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.class.Class.Insts.CoreCmpPartialEqClass : core.cmp.PartialEq class.Class
  class.Class := {
  eq := class.Class.Insts.CoreCmpPartialEqClass.eq
}

/-- [glaze_lasting_levers::class::{impl core::cmp::Eq for glaze_lasting_levers::class::Class}::assert_fields_are_eq]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.Class.Insts.CoreCmpEq.assert_fields_are_eq
  (self : class.Class) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_levers::class::{impl core::cmp::Eq for glaze_lasting_levers::class::Class}]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.class.Class.Insts.CoreCmpEq : core.cmp.Eq class.Class := {
  partialEqInst := class.Class.Insts.CoreCmpPartialEqClass
  assert_fields_are_eq := class.Class.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting_levers::class::{impl core::clone::Clone for glaze_lasting_levers::class::Constants}::clone]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.Constants.Insts.CoreCloneClone.clone
  (self : class.Constants) : Result class.Constants := do
  ok self

/-- Trait implementation: [glaze_lasting_levers::class::{impl core::clone::Clone for glaze_lasting_levers::class::Constants}]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.class.Constants.Insts.CoreCloneClone : core.clone.Clone class.Constants
  := {
  clone := class.Constants.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_levers::class::{impl core::marker::Copy for glaze_lasting_levers::class::Constants}]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.class.Constants.Insts.CoreMarkerCopy : core.marker.Copy class.Constants
  := {
  cloneInst := class.Constants.Insts.CoreCloneClone
}

/-- [glaze_lasting_levers::class::times]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.times
  (x : Std.U64) (k : Std.U32) : Result moulin_mpc.ring.int192.I192 := do
  let i ← moulin_mpc.ring.int192.I192.pow2 k
  moulin_mpc.ring.int192.I192.mul_u64 i x

/-- [glaze_lasting_levers::class::chain]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.chain
  (draws : Std.Usize) (x : Std.U64) (k : Std.U32) :
  Result glaze_lasting.params.Chain
  := do
  let i ← class.times x k
  ok { draws, extra := i }

/-- [glaze_lasting_levers::class::{glaze_lasting_levers::class::Class}::number]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.Class.number (self : class.Class) : Result Std.U8 := do
  let self1 := read_discriminant self
  let i ← lift (IScalar.hcast .U8 self1)
  i + 1#u8

/-- [glaze_lasting_levers::class::{glaze_lasting_levers::class::Class}::hashed]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.Class.hashed (self : class.Class) : Result Bool := do
  let self1 := read_discriminant self
  let i ← lift (IScalar.hcast .U8 self1)
  ok (i >= 3#u8)

/-- [glaze_lasting_levers::class::{glaze_lasting_levers::class::Class}::constants]:
    Source: 'glaze/lasting-levers/src/class.rs' -/
def _root_.glaze_lasting_levers.class.Class.constants (self : class.Class) : Result class.Constants := do
  let self1 := read_discriminant self
  let i ← lift (IScalar.hcast .Usize self1)
  let size ← i % 3#usize
  let (rows, gram, projection, product, beta_z) ←
    match self with
    | class.Class.A =>
      do
      let c ← class.chain 24#usize 5#u64 60#u32
      let c1 ← class.chain 45#usize 197#u64 114#u32
      let i1 ← class.times 65#u64 141#u32
      ok (47#usize, 27#i128, c, c1, i1)
    | class.Class.B =>
      do
      let c ← class.chain 23#usize 39#u64 57#u32
      let c1 ← class.chain 44#usize 43#u64 116#u32
      let i1 ← class.times 143#u64 144#u32
      ok (57#usize, 24#i128, c, c1, i1)
    | class.Class.C =>
      do
      let c ← class.chain 23#usize 37#u64 57#u32
      let c1 ← class.chain 44#usize 33#u64 116#u32
      let i1 ← class.times 161#u64 146#u32
      ok (67#usize, 22#i128, c, c1, i1)
    | class.Class.HashedA =>
      do
      let c ← class.chain 24#usize 181#u64 55#u32
      let c1 ← class.chain 45#usize 181#u64 114#u32
      let i1 ← class.times 173#u64 140#u32
      ok (70#usize, 28#i128, c, c1, i1)
    | class.Class.HashedB =>
      do
      let c ← class.chain 23#usize 5#u64 60#u32
      let c1 ← class.chain 44#usize 165#u64 114#u32
      let i1 ← class.times 3#u64 150#u32
      ok (85#usize, 25#i128, c, c1, i1)
    | class.Class.HashedC =>
      do
      let c ← class.chain 23#usize 19#u64 58#u32
      let c1 ← class.chain 44#usize 1#u64 121#u32
      let i1 ← class.times 27#u64 149#u32
      ok (99#usize, 23#i128, c, c1, i1)
  let i1 ←
    Array.index_usize
      (Array.make 3#usize [ 4096#usize, 16384#usize, 65536#usize ]) size
  let i2 ←
    Array.index_usize (Array.make 3#usize [ 59#u32, 60#u32, 60#u32 ]) size
  let i3 ←
    Array.index_usize (Array.make 3#usize [ 74#u32, 76#u32, 77#u32 ]) size
  let c ← class.chain 19#usize 43#u64 45#u32
  let c1 ← class.chain 18#usize 75#u64 42#u32
  let c2 ← class.chain 18#usize 99#u64 40#u32
  let c3 ← Array.index_usize (Array.make 3#usize [ c, c1, c2 ]) size
  let c4 ← class.chain 38#usize 253#u64 97#u32
  let c5 ← class.chain 38#usize 183#u64 96#u32
  let c6 ← class.chain 38#usize 183#u64 96#u32
  let c7 ← Array.index_usize (Array.make 3#usize [ c4, c5, c6 ]) size
  let i4 ← class.times 1#u64 111#u32
  ok
    {
      slots := i1,
      rows,
      cut := i2,
      z_bits := i3,
      gram,
      noise := c3,
      projection,
      product,
      lane := c7,
      beta_z,
      lane_bound := i4
    }

end glaze_lasting_levers
