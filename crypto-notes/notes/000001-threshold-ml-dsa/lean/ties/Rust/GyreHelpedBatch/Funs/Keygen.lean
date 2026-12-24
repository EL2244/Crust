-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Engine
import Rust.GyreHelpedBatch.Funs.Ext
import Rust.GyreHelpedBatch.Funs.Hash
import Rust.GyreHelpedBatch.Funs.Image
import Rust.GyreHelpedBatch.Funs.Keycircuit
import Rust.GyreHelpedBatch.Funs.Levels
import Rust.GyreHelpedBatch.Funs.Links
import Rust.GyreHelpedBatch.Funs.Pack
import Rust.GyreHelpedBatch.Funs.Shows
import Rust.GyreHelpedBatch.Funs.Wire
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::keygen::K_VALUES]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keygen.K_VALUES : Result Std.Usize := 11#usize * key.V_LEN

/-- [gyre_helped::keygen::SIGMA_VALUES]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keygen.SIGMA_VALUES : Result Std.Usize := 11#usize * 256#usize

/-- [gyre_helped::keygen::LINK_FIRST]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.LINK_FIRST : Std.U8 := 16#u8

/-- [gyre_helped::keygen::LINK_SECOND]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.LINK_SECOND : Std.U8 := 17#u8

/-- [gyre_helped::keygen::DEAL]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.DEAL : Std.U8 := 18#u8

/-- [gyre_helped::keygen::OPEN]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.OPEN : Std.U8 := 19#u8

/-- [gyre_helped::keygen::SEAL]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.SEAL : Std.U8 := 20#u8

/-- [gyre_helped::keygen::FINAL]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.FINAL : Std.U8 := 21#u8

/-- [gyre_helped::keygen::RHO_STAGE]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.RHO_STAGE : Std.U32 := 0#u32

/-- [gyre_helped::keygen::T_STAGE]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.T_STAGE : Std.U32 := 1#u32

/-- [gyre_helped::keygen::KID_STAGE]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.KID_STAGE : Std.U32 := 2#u32

/-- [gyre_helped::keygen::HAND_STAGE]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.HAND_STAGE : Std.U32 := 3#u32

/-- [gyre_helped::keygen::FORM_COIN_STAGE]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keygen.FORM_COIN_STAGE : Std.U32 := 4#u32

/-- [gyre_helped::keygen::{impl core::clone::Clone for gyre_helped::keygen::Committee}::clone]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.Insts.CoreCloneClone.clone
  (self : keygen.Committee) : Result keygen.Committee := do
  ok self

/-- Trait implementation: [gyre_helped::keygen::{impl core::clone::Clone for gyre_helped::keygen::Committee}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Committee.Insts.CoreCloneClone : core.clone.Clone keygen.Committee
  := {
  clone := keygen.Committee.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::keygen::{impl core::marker::Copy for gyre_helped::keygen::Committee}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Committee.Insts.CoreMarkerCopy : core.marker.Copy keygen.Committee
  := {
  cloneInst := keygen.Committee.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::keygen::{impl core::marker::StructuralPartialEq for gyre_helped::keygen::Committee}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Committee.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.Committee := {
}

/-- [gyre_helped::keygen::{impl core::cmp::PartialEq<gyre_helped::keygen::Committee> for gyre_helped::keygen::Committee}::eq]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.Insts.CoreCmpPartialEqCommittee.eq
  (self : keygen.Committee) (other : keygen.Committee) : Result Bool := do
  if self.shared = other.shared
  then
    if self.holders = other.holders
    then
      if self.threshold = other.threshold
      then
        if self.helpers = other.helpers
        then
          if self.corrupt = other.corrupt
          then
            if self.lanes = other.lanes
            then ok (self.level = other.level)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [gyre_helped::keygen::{impl core::cmp::PartialEq<gyre_helped::keygen::Committee> for gyre_helped::keygen::Committee}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
impl_def keygen.Committee.Insts.CoreCmpPartialEqCommittee : core.cmp.PartialEq
  keygen.Committee keygen.Committee := {
  eq := keygen.Committee.Insts.CoreCmpPartialEqCommittee.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.Committee.Insts.CoreCmpPartialEqCommittee
}

/-- [gyre_helped::keygen::{impl core::cmp::Eq for gyre_helped::keygen::Committee}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.Committee) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::keygen::{impl core::cmp::Eq for gyre_helped::keygen::Committee}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Committee.Insts.CoreCmpEq : core.cmp.Eq keygen.Committee := {
  partialEqInst := keygen.Committee.Insts.CoreCmpPartialEqCommittee
  assert_fields_are_eq := keygen.Committee.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::keygen::{impl core::fmt::Debug for gyre_helped::keygen::Committee}::fmt]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.Insts.CoreFmtDebug.fmt
  (self : keygen.Committee) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.holders
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.threshold
  let dyn2 := Dyn.mk _ core.fmt.DebugUsize self.helpers
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.corrupt
  let dyn4 := Dyn.mk _ core.fmt.DebugUsize self.lanes
  let dyn5 := Dyn.mk _ core.fmt.DebugUsize self.level
  let dyn6 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugBool) self.shared
  let values :=
    Array.to_slice
      (Array.make 7#usize [ dyn, dyn1, dyn2, dyn3, dyn4, dyn5, dyn6 ])
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        Rust.toStr "holders", Rust.toStr "threshold", Rust.toStr "helpers", Rust.toStr "corrupt",
        Rust.toStr "lanes", Rust.toStr "level", Rust.toStr "shared"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Committee") s values

/-- Trait implementation: [gyre_helped::keygen::{impl core::fmt::Debug for gyre_helped::keygen::Committee}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Committee.Insts.CoreFmtDebug : core.fmt.Debug keygen.Committee := {
  fmt := keygen.Committee.Insts.CoreFmtDebug.fmt
}

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::valid]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.valid (self : keygen.Committee) : Result Bool := do
  let counts : Bool ←
    if self.threshold >= 1#usize
    then
      if self.threshold <= self.holders
      then
        if self.holders <= key.MOST
        then
          if self.helpers <= key.MOST_HELPERS
          then
            if self.corrupt <= self.helpers
            then ok (self.level <= self.helpers)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  let shape : Bool ←
    if counts
    then
      if self.helpers >= 2#usize
      then
        if self.lanes >= 1#usize
        then
          do
          let i ← self.corrupt + 1#usize
          if self.lanes <= i
          then
            if self.level >= self.lanes
            then
              let i1 ← 2#usize * self.corrupt
              let i2 ← i1 + self.lanes
              let i3 ← i2 + self.level
              let i4 ← i3 - 2#usize
              ok (i4 < self.helpers)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  if shape
  then
    if self.shared
    then
      if self.threshold >= 2#usize
      then
        if self.helpers = self.holders
        then
          let i ← self.corrupt + 1#usize
          if i = self.threshold
          then
            let i1 ← self.holders + 1#usize
            let i2 ← 2#usize * self.threshold
            ok (i1 >= i2)
          else ok false
        else ok false
      else ok false
    else ok true
  else ok false

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::setting_a]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.setting_a
  (holders : Std.Usize) (threshold : Std.Usize) (lanes : Std.Usize)
  (level : Std.Usize) :
  Result (Option keygen.Committee)
  := do
  if threshold < 2#usize
  then ok none
  else
    let i ← threshold - 1#usize
    let b ←
      keygen.Committee.valid
        {
          holders,
          threshold,
          helpers := holders,
          corrupt := i,
          lanes,
          level,
          shared := true
        }
    if b
    then
      ok (some
        {
          holders,
          threshold,
          helpers := holders,
          corrupt := i,
          lanes,
          level,
          shared := true
        })
    else ok none

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::setting_b]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.setting_b
  (holders : Std.Usize) (threshold : Std.Usize) (helpers : Std.Usize)
  (corrupt : Std.Usize) (lanes : Std.Usize) (level : Std.Usize) :
  Result (Option keygen.Committee)
  := do
  let b ←
    keygen.Committee.valid
      { holders, threshold, helpers, corrupt, lanes, level, shared := false }
  if b
  then
    ok (some
      { holders, threshold, helpers, corrupt, lanes, level, shared := false })
  else ok none

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::parties]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.parties (self : keygen.Committee) : Result Std.Usize := do
  if self.shared
  then ok self.holders
  else self.helpers + self.holders

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::is_helper]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.is_helper
  (self : keygen.Committee) (p : Std.Usize) : Result Bool := do
  ok (p < self.helpers)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::is_holder]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.is_holder
  (self : keygen.Committee) (p : Std.Usize) : Result Bool := do
  if self.shared
  then ok true
  else ok (p >= self.helpers)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::holder_party]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.holder_party
  (self : keygen.Committee) (j : Std.Usize) : Result Std.Usize := do
  if self.shared
  then ok j
  else self.helpers + j

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::holder_of]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.holder_of
  (self : keygen.Committee) (p : Std.Usize) : Result Std.Usize := do
  if self.shared
  then ok p
  else p - self.helpers

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::shape]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.shape
  (self : keygen.Committee) : Result (Array Std.Usize 6#usize) := do
  ok
    (Array.make 6#usize [
      self.holders, self.threshold, self.helpers, self.corrupt, self.lanes,
      self.level
      ])

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::geometry]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.geometry
  (self : keygen.Committee) : Result (Option pack.Geometry) := do
  pack.Geometry.new self.helpers self.corrupt 1#usize

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::dealt_values]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.dealt_values
  (self : keygen.Committee) (p : Std.Usize) : Result Std.Usize := do
  let b ← keygen.Committee.is_holder self p
  let k ← if b
          then keygen.K_VALUES
          else ok 0#usize
  let b1 ← keygen.Committee.is_helper self p
  let i ← if b1
          then ok levels.BLIND
          else ok 0#usize
  k + i

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::seeds]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.seeds
  (self : keygen.Committee) (p : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let b ← keygen.Committee.is_holder self p
  let holder ← if b
               then keygen.Committee.holder_of self p
               else ok 0#usize
  let b1 ← keygen.Committee.is_helper self p
  levels.seeded self.helpers self.corrupt p b1 holder

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::sent]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.sent
  (self : keygen.Committee) (p : Std.Usize) (b : Std.Usize) :
  Result Std.Usize
  := do
  if p = b
  then ok 0#usize
  else
    let v ← keygen.Committee.seeds self p
    let s := alloc.vec.Vec.deref v
    let b1 ← levels.is_seeded s b
    if b1
    then ok 0#usize
    else let i ← keygen.Committee.dealt_values self p
         2#usize * i

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::handed]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.handed (self : keygen.Committee) : Result Std.Usize := do
  let i ← keygen.SIGMA_VALUES
  let i1 ← self.holders * i
  key.N1 + i1

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::bytes]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Committee.bytes_loop.body
  (shape : Array Std.Usize 6#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize shape i
    let i2 ← lift (UScalar.cast .U32 i1)
    let a ← lift (core.num.U32.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::bytes]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Committee.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (shape : Array Std.Usize 6#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.Committee.bytes_loop.body shape iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Committee}::bytes]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Committee.bytes
  (self : keygen.Committee) : Result (alloc.vec.Vec Std.U8) := do
  let shape ← keygen.Committee.shape self
  let out := alloc.vec.Vec.with_capacity Std.U8 28#usize
  let out1 ←
    keygen.Committee.bytes_loop { start := 0#usize, «end» := 6#usize } shape
      out
  let i ← lift (UScalar.cast_fromBool .U8 self.shared)
  alloc.vec.Vec.push out1 i

/-- [gyre_helped::keygen::{impl core::clone::Clone for gyre_helped::keygen::Step}::clone]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Step.Insts.CoreCloneClone.clone
  (self : keygen.Step) : Result keygen.Step := do
  ok self

/-- Trait implementation: [gyre_helped::keygen::{impl core::clone::Clone for gyre_helped::keygen::Step}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Step.Insts.CoreCloneClone : core.clone.Clone keygen.Step := {
  clone := keygen.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::keygen::{impl core::marker::Copy for gyre_helped::keygen::Step}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Step.Insts.CoreMarkerCopy : core.marker.Copy keygen.Step := {
  cloneInst := keygen.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::keygen::{impl core::marker::StructuralPartialEq for gyre_helped::keygen::Step}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.Step := {
}

/-- [gyre_helped::keygen::{impl core::cmp::PartialEq<gyre_helped::keygen::Step> for gyre_helped::keygen::Step}::eq]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Step.Insts.CoreCmpPartialEqStep.eq
  (self : keygen.Step) (other : keygen.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre_helped::keygen::{impl core::cmp::PartialEq<gyre_helped::keygen::Step> for gyre_helped::keygen::Step}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
impl_def keygen.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq
  keygen.Step keygen.Step := {
  eq := keygen.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.Step.Insts.CoreCmpPartialEqStep
}

/-- [gyre_helped::keygen::{impl core::cmp::Eq for gyre_helped::keygen::Step}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::keygen::{impl core::cmp::Eq for gyre_helped::keygen::Step}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Step.Insts.CoreCmpEq : core.cmp.Eq keygen.Step := {
  partialEqInst := keygen.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := keygen.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::keygen::{impl core::fmt::Debug for gyre_helped::keygen::Step}::fmt::__OFFSET]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keygen.DebugStep.fmt.__OFFSET : Array Std.Usize 15#usize :=
  Array.make 15#usize [
    0#usize, 5#usize, 9#usize, 16#usize, 21#usize, 28#usize, 32#usize,
    40#usize, 44#usize, 47#usize, 53#usize, 61#usize, 66#usize, 70#usize,
    76#usize
    ]

/-- [gyre_helped::keygen::{impl core::fmt::Debug for gyre_helped::keygen::Step}::fmt::__NAMES]
    Source: 'gyre-helped/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keygen.DebugStep.fmt.__NAMES : Str :=
  Rust.toStr
    "StartKeysCiphersDealsCircuitCoinCoinEchoFormRhoVectorProductsFinalDoneFailed"

/-- [gyre_helped::keygen::{impl core::fmt::Debug for gyre_helped::keygen::Step}::fmt]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Step.Insts.CoreFmtDebug.fmt
  (self : keygen.Step) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let self1 := read_discriminant self
  let __d ← lift (UScalar.cast .Usize self1)
  let s ← lift (Array.to_slice keygen.DebugStep.fmt.__OFFSET)
  core.fmt.Formatter.debug_c_like_enum_write_str f keygen.DebugStep.fmt.__NAMES
    s __d

/-- Trait implementation: [gyre_helped::keygen::{impl core::fmt::Debug for gyre_helped::keygen::Step}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Step.Insts.CoreFmtDebug : core.fmt.Debug keygen.Step := {
  fmt := keygen.Step.Insts.CoreFmtDebug.fmt
}

/-- [gyre_helped::keygen::tagged]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.tagged
  (tag : Std.U8) (body : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len body
  let i1 ← 1#usize + i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let out1 ← alloc.vec.Vec.push out tag
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 body

/-- [gyre_helped::keygen::seal_mac]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.seal_mac
  (key1 : Array Std.U8 32#usize) (run : Array Std.U8 64#usize)
  (p : (Std.Usize × Std.Usize)) (stage : Std.U32)
  (digest : Array Std.U8 64#usize) (body : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let («from», «to») := p
  let i ← lift (UScalar.cast .U32 «from»)
  let a ← lift (core.num.U32.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U32 «to»)
  let b ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (core.num.U32.to_le_bytes stage)
  let s1 ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 115#u8, 101#u8, 97#u8, 108#u8
        ]))
  let s2 ← lift (Array.to_slice key1)
  let s3 ← lift (Array.to_slice run)
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice b)
  let s6 ← lift (Array.to_slice s)
  let s7 ← lift (Array.to_slice digest)
  let s8 ←
    lift (Array.to_slice (Array.make 7#usize [ s2, s3, s4, s5, s6, s7, body ]))
  hash.short s1 s8

/-- [gyre_helped::keygen::read_lists]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.read_lists_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool) ((Slice Std.U8) × Std.Usize
    × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, out, ok1))
  | some _ =>
    let (r1, r2) ← wire.Reader.values r n
    match r1 with
    | core.result.Result.Ok v =>
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, r2, out1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, r2, out, false))

/-- [gyre_helped::keygen::read_lists]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.read_lists_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (r : wire.Reader)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × Bool)
  := do
  loop
    (fun (iter1, r1, out1, ok2) => keygen.read_lists_loop.body n iter1 r1 out1
      ok2)
    (iter, r, out, ok1)

/-- [gyre_helped::keygen::read_lists]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.read_lists
  (incoming : Slice Std.U8) (m : Std.Usize) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    wire.Abort)
  := do
  let r ← wire.Reader.new incoming
  let (r1, r2) ← wire.Reader.number r m
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val != m
    then ok (core.result.Result.Err wire.Abort.Malformed)
    else
      let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) m
      let (s, i, out1, ok1) ←
        keygen.read_lists_loop { start := 0#usize, «end» := m } n r2 out true
      if ok1
      then
        let r3 ← wire.Reader.end { bytes := s, «at» := i }
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok out1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame
            wire.Abort) residual
      else ok (core.result.Result.Err wire.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame
      wire.Abort) residual

/-- [gyre_helped::keygen::elements]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.elements_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ← 11#usize * e
    let e1 ← extension.Ext.at 11#usize values i
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::elements]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.elements_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, out1) => keygen.elements_loop.body values iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::elements]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.elements
  (values : Slice Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (extension.Ext 11#usize) count
  keygen.elements_loop { start := 0#usize, «end» := count } values out

/-- [gyre_helped::keygen::half]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.half_loop.body
  (points : Slice Std.U32) (odd : Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← 2#usize * c
    let i1 ← lift (UScalar.cast_fromBool .Usize odd)
    let i2 ← i + i1
    let i3 ← Slice.index_usize points i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::half]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.half_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32) (odd : Bool)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.half_loop.body points odd iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::half]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.half
  (points : Slice Std.U32) (odd : Bool) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  keygen.half_loop { start := 0#usize, «end» := n } points odd out

/-- [gyre_helped::keygen::distinct]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.distinct_loop0_loop0.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (distinct : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done distinct)
  | some q =>
    let v ← Slice.index_usize keys p
    let v1 ← Slice.index_usize keys q
    let b ← alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v v1
    if b
    then ok (cont (iter1, false))
    else ok (cont (iter1, distinct))

/-- [gyre_helped::keygen::distinct]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.distinct_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (distinct : Bool) (p : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, distinct1) => keygen.distinct_loop0_loop0.body keys p iter1
      distinct1)
    (iter, distinct)

/-- [gyre_helped::keygen::distinct]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.distinct_loop0.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (distinct : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done distinct)
  | some p =>
    let i ← p + 1#usize
    let i1 := Slice.len keys
    let distinct1 ←
      keygen.distinct_loop0_loop0 { start := i, «end» := i1 } keys distinct p
    ok (cont (iter1, distinct1))

/-- [gyre_helped::keygen::distinct]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.distinct_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (distinct : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, distinct1) => keygen.distinct_loop0.body keys iter1 distinct1)
    (iter, distinct)

/-- [gyre_helped::keygen::distinct]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.distinct (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  keygen.distinct_loop0 { start := 0#usize, «end» := i } keys true

/-- [gyre_helped::keygen::listed]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.listed_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some p =>
    let v ← Slice.index_usize keys p
    let s := alloc.vec.Vec.deref v
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1))

/-- [gyre_helped::keygen::listed]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.listed_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => keygen.listed_loop.body keys iter1 all1)
    (iter, all)

/-- [gyre_helped::keygen::listed]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.listed
  (keys : Slice (alloc.vec.Vec Std.U8)) : Result (Array Std.U8 64#usize) := do
  let i := Slice.len keys
  let i1 ← i * ext.KEY_BYTES
  let all := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len keys
  let all1 ← keygen.listed_loop { start := 0#usize, «end» := i2 } keys all
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 112#u8, 97#u8, 114#u8, 116#u8, 105#u8, 101#u8,
        115#u8
        ]))
  let s1 := alloc.vec.Vec.deref all1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  hash.digest s s2

/-- [gyre_helped::keygen::parties]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.parties_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some p =>
    if ok1
    then
      let v ← Slice.index_usize keys p
      let i := alloc.vec.Vec.len v
      ok (cont (iter1, i = ext.KEY_BYTES))
    else ok (cont (iter1, false))

/-- [gyre_helped::keygen::parties]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.parties_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.parties_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::keygen::parties]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.parties
  (committee : keygen.Committee) (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let b ← keygen.Committee.valid committee
  if b
  then
    let i := Slice.len keys
    let i1 ← keygen.Committee.parties committee
    if i != i1
    then ok none
    else
      let i2 := Slice.len keys
      let ok1 ← keygen.parties_loop { start := 0#usize, «end» := i2 } keys true
      if ok1
      then let a ← keygen.listed keys
           ok (some a)
      else ok none
  else ok none

/-- [gyre_helped::keygen::run_name]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.run_name
  (task : Array Std.U8 32#usize) (committee : keygen.Committee)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice task)
  let v ← keygen.Committee.bytes committee
  let s2 := alloc.vec.Vec.deref v
  let a ← keygen.listed keys
  let s3 ← lift (Array.to_slice a)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  hash.digest s s4

/-- [gyre_helped::keygen::public_of]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.public_of
  (rho : Array Std.U8 32#usize) (t : Slice Std.U32)
  (kid : Array Std.U8 64#usize) (committee : keygen.Committee) :
  Result (core.result.Result key.Public wire.Abort)
  := do
  let a ← keygen.Committee.shape committee
  let o ← key.Public.new rho t kid a
  let r ← core.option.Option.ok_or o wire.Abort.Rule
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Public (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::unboxed]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.unboxed {T : Type} (part : Option T) : Result (Option T) := do
  match part with
  | none => ok none
  | some _ => ok part

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::forget_run]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.forget_run_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some d =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) v d
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::forget_run]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.forget_run_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => keygen.Party.forget_run_loop0.body iter1 v1)
    (iter, v)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::forget_run]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.forget_run_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (extension.Ext 11#usize))) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::forget_run]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.forget_run_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result Unit
  := do
  loop
    (fun (iter1, v1) => keygen.Party.forget_run_loop1.body iter1 v1)
    (iter, v)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::forget_run]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.forget_run (self : keygen.Party) : Result keygen.Party := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.products_nonce
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.values
  let i := alloc.vec.Vec.len self.dealt
  let v1 ←
    keygen.Party.forget_run_loop0 { start := 0#usize, «end» := i } self.dealt
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.s
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.rho_points
  let i1 := alloc.vec.Vec.len self.sigma
  keygen.Party.forget_run_loop1 { start := 0#usize, «end» := i1 } self.sigma
  match self.links with
  | none =>
    ok
      {
        self
          with
          seed := a,
          linking := none,
          values := v,
          dealt := v1,
          circuit := none,
          products := none,
          s := v2,
          rho_points := v3,
          products_nonce := a1,
          sigma := (alloc.vec.Vec.new (alloc.vec.Vec (extension.Ext 11#usize)))
      }
  | some links1 =>
    let links2 ← links.Links.forget_run links1
    ok
      {
        self
          with
          seed := a,
          linking := none,
          links := (some links2),
          values := v,
          dealt := v1,
          circuit := none,
          products := none,
          s := v2,
          rho_points := v3,
          products_nonce := a1,
          sigma := (alloc.vec.Vec.new (alloc.vec.Vec (extension.Ext 11#usize)))
      }

/-- [gyre_helped::keygen::{impl core::ops::drop::Drop for gyre_helped::keygen::Party}::drop]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.Insts.CoreOpsDropDrop.drop
  (self : keygen.Party) : Result keygen.Party := do
  keygen.Party.forget_run self

/-- Trait implementation: [gyre_helped::keygen::{impl core::ops::drop::Drop for gyre_helped::keygen::Party}]
    Source: 'gyre-helped/src/keygen.rs' -/
@[reducible]
def _root_.gyre_helped.keygen.Party.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Party := {
  drop := keygen.Party.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::new]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.new
  (committee : keygen.Committee) (me : Std.Usize)
  (task : Array Std.U8 32#usize) (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (own : Array Std.U8 64#usize) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result keygen.Party wire.Abort)
  := do
  let b ← keygen.Committee.valid committee
  if b
  then
    let i ← keygen.Committee.parties committee
    if me >= i
    then ok (core.result.Result.Err wire.Abort.Rule)
    else
      let i1 := alloc.vec.Vec.len keys
      let i2 ← keygen.Committee.parties committee
      if i1 != i2
      then ok (core.result.Result.Err wire.Abort.Rule)
      else
        let s := alloc.vec.Vec.deref keys
        let b1 ← keygen.distinct s
        if b1
        then
          let o ← keygen.Committee.geometry committee
          let r ← core.option.Option.ok_or o wire.Abort.Rule
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let s1 := alloc.vec.Vec.deref keys
            let run ← keygen.run_name task committee s1
            let s2 ←
              lift (Array.to_slice
                (Array.make 19#usize [
                  103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8,
                  108#u8, 112#u8, 101#u8, 100#u8, 47#u8, 112#u8, 114#u8,
                  105#u8, 118#u8, 97#u8, 116#u8, 101#u8
                  ]))
            let s3 ← lift (Array.to_slice seed)
            let s4 ← lift (Array.to_slice own)
            let s5 ← lift (Array.to_slice run)
            let s6 ← lift (Array.to_slice (Array.make 3#usize [ s3, s4, s5 ]))
            let «private» ← hash.short s2 s6
            let r1 ← links.Linking.new me run keys own seed «private»
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s7 ←
                lift (Array.to_slice
                  (Array.make 18#usize [
                    103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8,
                    108#u8, 112#u8, 101#u8, 100#u8, 47#u8, 118#u8, 97#u8,
                    108#u8, 117#u8, 101#u8, 115#u8
                    ]))
              let s8 ← lift (Array.to_slice seed)
              let s9 ← lift (Array.to_slice own)
              let s10 ← lift (Array.to_slice run)
              let s11 ←
                lift (Array.to_slice (Array.make 3#usize [ s8, s9, s10 ]))
              let stream ← hash.stream s7 s11
              let i3 ← keygen.Committee.dealt_values committee me
              let (values, _) ← hash.uniforms stream i3
              let a := Array.repeat 32#usize 0#u8
              let a1 := Array.repeat 32#usize 0#u8
              let a2 := Array.repeat 32#usize 0#u8
              let a3 := Array.repeat 64#usize 0#u8
              ok (core.result.Result.Ok
                {
                  committee,
                  geo := val,
                  me,
                  task,
                  run,
                  seed,
                  step := keygen.Step.Start,
                  linking := (some val1),
                  links := none,
                  values,
                  dealt := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
                  circuit := none,
                  products := none,
                  dg := run,
                  s := (alloc.vec.Vec.new Std.U32),
                  rho_points := (alloc.vec.Vec.new Std.U32),
                  sealed := (alloc.vec.Vec.new Std.U32),
                  opened := (alloc.vec.Vec.new Std.U32),
                  form_coin := (extension.Ext.ZERO 16#usize),
                  products_nonce := a,
                  products_task := a1,
                  rho := a2,
                  t := (alloc.vec.Vec.new Std.U32),
                  sigma :=
                    (alloc.vec.Vec.new
                      (alloc.vec.Vec
                      (extension.Ext
                      11#usize))),
                  «public» := none,
                  kid := a3,
                  holder_key := none,
                  helper_key := none
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.Party (core.convert.FromSame wire.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.Party (core.convert.FromSame wire.Abort) residual
        else ok (core.result.Result.Err wire.Abort.Rule)
  else ok (core.result.Result.Err wire.Abort.Rule)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::step]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.step (self : keygen.Party) : Result keygen.Step := do
  ok self.step

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::public]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.public
  (self : keygen.Party) : Result (Option key.Public) := do
  let b ← keygen.Step.Insts.CoreCmpPartialEqStep.eq self.step keygen.Step.Done
  if b
  then
    core.option.Option.as_deref (core.ops.deref.DerefBoxInst key.Public)
      self.public
  else ok none

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::take_public]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.take_public
  (self : keygen.Party) : Result ((Option key.Public) × keygen.Party) := do
  let b ← keygen.Step.Insts.CoreCmpPartialEqStep.eq self.step keygen.Step.Done
  if b
  then
    let (o, o1) := core.option.Option.take self.public
    let o2 ← keygen.unboxed o
    ok (o2, { self with «public» := o1 })
  else ok (none, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::holder_key]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.holder_key
  (self : keygen.Party) : Result ((Option key.HolderKey) × keygen.Party) := do
  let b ← keygen.Step.Insts.CoreCmpPartialEqStep.eq self.step keygen.Step.Done
  if b
  then
    let (o, o1) := core.option.Option.take self.holder_key
    let o2 ← keygen.unboxed o
    ok (o2, { self with holder_key := o1 })
  else ok (none, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::helper_key]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.helper_key
  (self : keygen.Party) : Result ((Option key.HelperKey) × keygen.Party) := do
  let b ← keygen.Step.Insts.CoreCmpPartialEqStep.eq self.step keygen.Step.Done
  if b
  then
    let (o, o1) := core.option.Option.take self.helper_key
    let o2 ← keygen.unboxed o
    ok (o2, { self with helper_key := o1 })
  else ok (none, self)

/-- [gyre_helped::keygen::hand_body]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.hand_body
  (image1 : Slice Std.U8) (rho : Array Std.U8 32#usize) (t : Slice Std.U32)
  (points : Slice Std.U32) (masks : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 image1
  let s ← lift (Array.to_slice rho)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let v ← hash.bytes_of t
  let s1 := alloc.vec.Vec.deref v
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let v1 ← hash.bytes_of points
  let s2 := alloc.vec.Vec.deref v1
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let v2 ← hash.bytes_of masks
  let s3 := alloc.vec.Vec.deref v2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::links]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.links
  (self : keygen.Party) :
  Result (core.result.Result links.Links wire.Abort)
  := do
  let o ←
    core.option.Option.as_deref (core.ops.deref.DerefBoxInst links.Links)
      self.links
  core.option.Option.ok_or o wire.Abort.Step

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::masks_from]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.masks_from
  (self : keygen.Party) (a : Std.Usize) (seeded : Bool)
  (sent : alloc.vec.Vec Std.U32) (len : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let r ← keygen.Party.impl.links self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let key1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) val.run a
    if seeded
    then
      let s ← levels.stream key1 self.run levels.Use.Mask a self.me
      let (v, _) ← hash.uniforms s len
      ok (core.result.Result.Ok v)
    else
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sent)
      let s1 ← levels.pad key1 self.run levels.Use.MaskPad (a, self.me) s false
      let sent1 := deref_mut_back s1
      ok (core.result.Result.Ok sent1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_part]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.hand_part
  (self : keygen.Party) (r : wire.Reader) (a : Std.Usize)
  (head : ((Array Std.U8 32#usize) × (Slice Std.U32) × (Array Std.U8 64#usize)
  × (Slice Std.U8))) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × Bool) wire.Abort) × wire.Reader)
  := do
  let (a1, s, a2, s1) := head
  let len ← keygen.Committee.handed self.committee
  let j ← keygen.Committee.holder_of self.committee self.me
  let (r1, r2) ← wire.Reader.values r len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← levels.mask_seeds self.committee.holders self.committee.threshold a
    let s2 := alloc.vec.Vec.deref v
    let seeded ← levels.is_seeded s2 j
    if seeded
    then
      let (r3, r4) ← wire.Reader.values r2 0#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← wire.Reader.short r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r7 ← keygen.Party.impl.links self
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let key1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 32#usize)) val3.lasting a
            let s3 := alloc.vec.Vec.deref val
            let s4 := alloc.vec.Vec.deref val1
            let body ← keygen.hand_body s1 a1 s s3 s4
            let s5 ← lift (Array.to_slice val2)
            let s6 := alloc.vec.Vec.deref body
            let a3 ←
              keygen.seal_mac key1 self.run (a, self.me) keygen.HAND_STAGE a2
                s6
            let s7 ← lift (Array.to_slice a3)
            let holds ← wire.same s5 s7
            let r8 ← keygen.Party.masks_from self a true val1 len
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              ok (core.result.Result.Ok (val, val4, holds), r6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
                  (core.convert.FromSame wire.Abort) residual
              ok (r9, r6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r8 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
                (core.convert.FromSame wire.Abort) residual
            ok (r8, r6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
              (core.convert.FromSame wire.Abort) residual
          ok (r7, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
            (core.convert.FromSame wire.Abort) residual
        ok (r5, r4)
    else
      let (r3, r4) ← wire.Reader.values r2 len
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← wire.Reader.short r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r7 ← keygen.Party.impl.links self
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let key1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 32#usize)) val3.lasting a
            let s3 := alloc.vec.Vec.deref val
            let s4 := alloc.vec.Vec.deref val1
            let body ← keygen.hand_body s1 a1 s s3 s4
            let s5 ← lift (Array.to_slice val2)
            let s6 := alloc.vec.Vec.deref body
            let a3 ←
              keygen.seal_mac key1 self.run (a, self.me) keygen.HAND_STAGE a2
                s6
            let s7 ← lift (Array.to_slice a3)
            let holds ← wire.same s5 s7
            let r8 ← keygen.Party.masks_from self a false val1 len
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              ok (core.result.Result.Ok (val, val4, holds), r6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
                  (core.convert.FromSame wire.Abort) residual
              ok (r9, r6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r8 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
                (core.convert.FromSame wire.Abort) residual
            ok (r8, r6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
              (core.convert.FromSame wire.Abort) residual
          ok (r7, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
            (core.convert.FromSame wire.Abort) residual
        ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
        (core.convert.FromSame wire.Abort) residual
    ok (r3, r2)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_holder_key]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.make_holder_key_loop0.body
  (n : Std.Usize) (i : Std.Usize) (m : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (b : Bool) (links1 : links.Links)
  (iter : core.ops.range.Range Std.Usize)
  (holders : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (links.Links × (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (links1, holders))
  | some j =>
    let i4 ←
      keygen.Committee.holder_party
        {
          holders := n,
          threshold := i,
          helpers := m,
          corrupt := i1,
          lanes := i2,
          level := i3,
          shared := b
        } j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1.lasting i4
    let holders1 ← alloc.vec.Vec.push holders a
    ok (cont (iter1, holders1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_holder_key]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.make_holder_key_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (m : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) 
  (b : Bool) (links1 : links.Links)
  (holders : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (links.Links × (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, holders1) => keygen.Party.make_holder_key_loop0.body n i m i1
      i2 i3 b links1 iter1 holders1)
    (iter, holders)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_holder_key]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.make_holder_key_loop1.body
  (links1 : links.Links) (iter : core.ops.range.Range Std.Usize)
  (helpers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done helpers)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1.lasting a
    let helpers1 ← alloc.vec.Vec.push helpers a1
    ok (cont (iter1, helpers1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_holder_key]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.make_holder_key_loop1
  (iter : core.ops.range.Range Std.Usize) (links1 : links.Links)
  (helpers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, helpers1) => keygen.Party.make_holder_key_loop1.body links1
      iter1 helpers1)
    (iter, helpers)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_holder_key]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.make_holder_key
  (self : keygen.Party) («public» : key.Public) (s1 : alloc.vec.Vec Std.U32)
  (sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (core.result.Result key.HolderKey wire.Abort)
  := do
  let r ← keygen.Party.impl.links self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let holders :=
      alloc.vec.Vec.with_capacity (Array Std.U8 32#usize)
        self.committee.holders
    let helpers :=
      alloc.vec.Vec.with_capacity (Array Std.U8 32#usize)
        self.committee.helpers
    let (links1, holders1) ←
      keygen.Party.make_holder_key_loop0
        { start := 0#usize, «end» := self.committee.holders }
        self.committee.holders self.committee.threshold self.committee.helpers
        self.committee.corrupt self.committee.lanes self.committee.level
        self.committee.shared val holders
    let helpers1 ←
      keygen.Party.make_holder_key_loop1
        { start := 0#usize, «end» := self.committee.helpers } links1 helpers
    let i ← keygen.K_VALUES
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) self.values { «end» := i }
    let k ← keygen.elements s key.V_LEN
    let i1 ← keygen.Committee.holder_of self.committee self.me
    let o ← key.HolderKey.new «public» i1 s1 sigma k holders1 helpers1
    core.option.Option.ok_or o wire.Abort.Rule
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.HolderKey (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::handed]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.handed_loop0_loop0.body
  (points : alloc.vec.Vec Std.U32) (masks : alloc.vec.Vec Std.U32)
  (weight : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (shares : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some v =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) shares
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 v
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        points v
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) masks
        v
    let i3 ← mldsa.ring.add i1 i2
    let i4 ← mldsa.ring.mul weight i3
    let i5 ← mldsa.ring.add i i4
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) shares
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v2 v
    let v3 := index_mut_back i5
    let shares1 := deref_mut_back v3
    ok (cont (iter1, shares1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::handed]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.handed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shares : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (points : alloc.vec.Vec Std.U32) (masks : alloc.vec.Vec Std.U32)
  (weight : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, shares1) => keygen.Party.handed_loop0_loop0.body points masks
      weight iter1 shares1)
    (iter, shares)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::handed]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.handed_loop0.body
  (n : Std.Usize) (i : Std.Usize) (m : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (b : Bool) (g : pack.Geometry)
  (i4 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 32#usize) (s : keygen.Step) (o : Option links.Linking)
  (o1 : Option links.Links) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (o2 : Option (engine.Helper keycircuit.KeyCircuit))
  (o3 : Option (engine.Helper keycircuit.Sigmas)) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (e : extension.Ext 16#usize) (a4 : Array Std.U8 32#usize)
  (a5 : Array Std.U8 32#usize) (a6 : Array Std.U8 32#usize)
  (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (o4 : Option key.Public) (a7 : Array Std.U8 64#usize)
  (o5 : Option key.HolderKey) (o6 : Option key.HelperKey) (len : Std.Usize)
  (rho : Array Std.U8 32#usize) (t : alloc.vec.Vec Std.U32)
  (kid : Array Std.U8 64#usize) (image1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (shares : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (ok1 : Bool)
  (going : Bool) (why : wire.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × Bool × Bool × wire.Abort)
    (pack.Geometry × (Slice Std.U8) × Std.Usize × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × Bool × Bool × wire.Abort))
  := do
  let (o7, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o7 with
  | none => ok (done (g, r.bytes, r.at, shares, ok1, going, why))
  | some a8 =>
    if going
    then
      let s1 := alloc.vec.Vec.deref t
      let s2 := alloc.vec.Vec.deref image1
      let (r1, r2) ←
        keygen.Party.hand_part
          {
            committee :=
              {
                holders := n,
                threshold := i,
                helpers := m,
                corrupt := i1,
                lanes := i2,
                level := i3,
                shared := b
              },
            geo := g,
            me := i4,
            task := a,
            run := a1,
            seed := a2,
            step := s,
            linking := o,
            links := o1,
            values := v,
            dealt := v1,
            circuit := o2,
            products := o3,
            dg := a3,
            s := v2,
            rho_points := v3,
            sealed := v4,
            opened := v5,
            form_coin := e,
            products_nonce := a4,
            products_task := a5,
            rho := a6,
            t := v6,
            sigma := v7,
            «public» := o4,
            kid := a7,
            holder_key := o5,
            helper_key := o6
          } r a8 (rho, s1, kid, s2)
      match r1 with
      | core.result.Result.Ok t1 =>
        let (points, masks, holds) := t1
        let ok2 ← if ok1
                  then ok holds
                  else ok false
        let v8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) g.to_lanes 0#usize
        let weight ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            v8 a8
        let shares1 ←
          keygen.Party.handed_loop0_loop0 { start := 0#usize, «end» := len }
            shares points masks weight
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) masks
        ok (cont (iter1, r2, shares1, ok2, true, why))
      | core.result.Result.Err e1 =>
        ok (cont (iter1, r2, shares, ok1, false, e1))
    else ok (cont (iter1, r, shares, ok1, false, why))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::handed]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.handed_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (m : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) 
  (b : Bool) (g : pack.Geometry) (i4 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize) (s : keygen.Step)
  (o : Option links.Linking) (o1 : Option links.Links)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (o2 : Option (engine.Helper keycircuit.KeyCircuit))
  (o3 : Option (engine.Helper keycircuit.Sigmas)) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (v5 : alloc.vec.Vec Std.U32)
  (e : extension.Ext 16#usize) (a4 : Array Std.U8 32#usize)
  (a5 : Array Std.U8 32#usize) (a6 : Array Std.U8 32#usize)
  (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (o4 : Option key.Public) (a7 : Array Std.U8 64#usize)
  (o5 : Option key.HolderKey) (o6 : Option key.HelperKey) (len : Std.Usize)
  (r : wire.Reader) (rho : Array Std.U8 32#usize) (t : alloc.vec.Vec Std.U32)
  (kid : Array Std.U8 64#usize) (image1 : alloc.vec.Vec Std.U8)
  (shares : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (ok1 : Bool)
  (going : Bool) (why : wire.Abort) :
  Result (pack.Geometry × (Slice Std.U8) × Std.Usize × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × Bool × Bool × wire.Abort)
  := do
  loop
    (fun (iter1, r1, shares1, ok2, going1, why1) =>
      keygen.Party.handed_loop0.body n i m i1 i2 i3 b g i4 a a1 a2 s o o1 v v1
      o2 o3 a3 v2 v3 v4 v5 e a4 a5 a6 v6 v7 o4 a7 o5 o6 len rho t kid image1
      iter1 r1 shares1 ok2 going1 why1)
    (iter, r, shares, ok1, going, why)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::handed]: loop body 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.handed_loop1.body
  (shares : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sigma)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) shares
    let i1 ← keygen.SIGMA_VALUES
    let i2 ← i * i1
    let i3 ← key.N1 + i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i3 }
    let v1 ← keygen.elements s 256#usize
    let sigma1 ← alloc.vec.Vec.push sigma v1
    ok (cont (iter1, sigma1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::handed]: loop 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.handed_loop1
  (iter : core.ops.range.Range Std.Usize)
  (shares : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, sigma1) => keygen.Party.handed_loop1.body shares iter1 sigma1)
    (iter, sigma)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::handed]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.handed
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result Unit wire.Abort) × keygen.Party)
  := do
  let len ← keygen.Committee.handed self.committee
  let r ← wire.Reader.new incoming
  let (r1, r2) ← wire.Reader.short r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← wire.Reader.values r2 key.N2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← wire.Reader.digest r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref val1
        let a := Array.repeat 64#usize 0#u8
        let r7 ← keygen.public_of val s a self.committee
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s1 ←
            lift (Array.to_slice
              (Array.make 15#usize [
                103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
                112#u8, 101#u8, 100#u8, 47#u8, 107#u8, 105#u8, 100#u8
                ]))
          let s2 ← lift (Array.to_slice self.run)
          let s3 ← lift (Array.to_slice val2)
          let v ← keygen.Committee.bytes self.committee
          let s4 := alloc.vec.Vec.deref v
          let s5 := alloc.vec.Vec.deref val3.pk
          let s6 ←
            lift (Array.to_slice (Array.make 4#usize [ s2, s3, s4, s5 ]))
          let kid ← hash.digest s1 s6
          let image1 ← image.image val3
          let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 len
          let shares ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
          let (g, s7, i, shares1, ok1, going, why) ←
            keygen.Party.handed_loop0
              { start := 0#usize, «end» := self.committee.helpers }
              self.committee.holders self.committee.threshold
              self.committee.helpers self.committee.corrupt
              self.committee.lanes self.committee.level self.committee.shared
              self.geo self.me self.task self.run self.seed self.step
              self.linking self.links self.values self.dealt self.circuit
              self.products self.dg self.s self.rho_points self.sealed
              self.opened self.form_coin self.products_nonce self.products_task
              self.rho self.t self.sigma self.public self.kid self.holder_key
              self.helper_key len r6 val val1 kid image1 shares true true
              wire.Abort.Malformed
          if going
          then
            let r8 ← wire.Reader.end { bytes := s7, «at» := i }
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              if ok1
              then
                let s8 := alloc.vec.Vec.deref val1
                let r9 ← keygen.public_of val s8 kid self.committee
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let sigma :=
                    alloc.vec.Vec.with_capacity (alloc.vec.Vec (extension.Ext
                      11#usize)) self.committee.holders
                  let sigma1 ←
                    keygen.Party.handed_loop1
                      { start := 0#usize, «end» := self.committee.holders }
                      shares1 sigma
                  let v2 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U32.Insts.ZeroizeDefaultIsZeroes)) shares1
                  let s9 ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) v2
                      { «end» := key.N1 }
                  let s11 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s9
                  let r10 ←
                    keygen.Party.make_holder_key { self with geo := g } val4
                      s11 sigma1
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    ok (core.result.Result.Ok (),
                      {
                        self
                          with
                          geo := g,
                          rho := val,
                          t := val1,
                          «public» := (some val4),
                          kid,
                          holder_key := (some val5)
                      })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r11 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame wire.Abort) residual
                    ok (r11, { self with geo := g })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r10 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame wire.Abort) residual
                  ok (r10, { self with geo := g })
              else
                ok (core.result.Result.Err wire.Abort.Echo,
                  { self with geo := g })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame wire.Abort) residual
              ok (r9, { self with geo := g })
          else ok (core.result.Result.Err why, { self with geo := g })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r8 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame wire.Abort) residual
          ok (r8, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame wire.Abort) residual
        ok (r7, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame wire.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame wire.Abort) residual
    ok (r3, self)

/-- [gyre_helped::keygen::read_macs]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.read_macs_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (row : alloc.vec.Vec (Array Std.U8 32#usize)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool) ((Slice Std.U8) × Std.Usize
    × (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, row, ok1))
  | some _ =>
    let (r1, r2) ← wire.Reader.short r
    match r1 with
    | core.result.Result.Ok mac =>
      let row1 ← alloc.vec.Vec.push row mac
      ok (cont (iter1, r2, row1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, r2, row, false))

/-- [gyre_helped::keygen::read_macs]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.read_macs_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (row : alloc.vec.Vec (Array Std.U8 32#usize)) (ok1 : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (Array Std.U8 32#usize))
    × Bool)
  := do
  loop
    (fun (iter1, r1, row1, ok2) => keygen.read_macs_loop.body iter1 r1 row1
      ok2)
    (iter, r, row, ok1)

/-- [gyre_helped::keygen::read_macs]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.read_macs
  (r : wire.Reader) (m : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize))
    wire.Abort) × wire.Reader)
  := do
  let row := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) m
  let (s, i, row1, ok1) ←
    keygen.read_macs_loop { start := 0#usize, «end» := m } r row true
  if ok1
  then ok (core.result.Result.Ok row1, { bytes := s, «at» := i })
  else
    ok (core.result.Result.Err wire.Abort.Malformed, { bytes := s, «at» := i })

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::image]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.image
  (self : keygen.Party) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) wire.Abort)
  := do
  let o ←
    core.option.Option.as_deref (core.ops.deref.DerefBoxInst key.Public)
      self.public
  let r ← core.option.Option.ok_or o wire.Abort.Step
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← image.image val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::echoed]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.echoed_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (macs : alloc.vec.Vec (Array Std.U8 32#usize))
  (image1 : alloc.vec.Vec Std.U8) (links1 : links.Links)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some a2 =>
    if a2 != i
    then
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) links1.lasting a2
      let s := alloc.vec.Vec.deref image1
      let expected ← keygen.seal_mac a3 a (a2, i) keygen.KID_STAGE a1 s
      if ok1
      then
        let a4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) macs a2
        let s1 ← lift (Array.to_slice a4)
        let s2 ← lift (Array.to_slice expected)
        let ok2 ← wire.same s1 s2
        ok (cont (iter1, ok2))
      else ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::echoed]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.echoed_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (macs : alloc.vec.Vec (Array Std.U8 32#usize))
  (image1 : alloc.vec.Vec Std.U8) (links1 : links.Links) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.Party.echoed_loop.body i a a1 macs image1
      links1 iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::echoed]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.echoed
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result Unit wire.Abort) × keygen.Party)
  := do
  let r ← wire.Reader.new incoming
  let (r1, r2) ← keygen.read_macs r self.committee.helpers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r4 ← keygen.Party.image self
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r5 ← keygen.Party.impl.links self
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let ok1 ←
            keygen.Party.echoed_loop
              { start := 0#usize, «end» := self.committee.helpers } self.me
              self.run self.kid val val1 val2 true
          if ok1
          then ok (core.result.Result.Ok (), self)
          else ok (core.result.Result.Err wire.Abort.Echo, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame wire.Abort) residual
          ok (r6, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame wire.Abort) residual
        ok (r5, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame wire.Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame wire.Abort) residual
    ok (r3, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::last]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.last
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let b ← keygen.Committee.is_helper self.committee self.me
  if b
  then
    let (r, self1) ← keygen.Party.echoed self incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let self2 ← keygen.Party.forget_run self1
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
        { self2 with step := keygen.Step.Done, links := none })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r1, self1)
  else
    let (r, self1) ← keygen.Party.handed self incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let self2 ← keygen.Party.forget_run self1
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
        { self2 with step := keygen.Step.Done, links := none })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r1, self1)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_helper_key]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.make_helper_key_loop0.body
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (links1 : links.Links)
  (iter : core.ops.range.Range Std.Usize)
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (keys : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize))) × (alloc.vec.Vec (Array Std.U8
    32#usize))) (links.Links × (alloc.vec.Vec (alloc.vec.Vec (extension.Ext
    11#usize))) × (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (links1, k, keys))
  | some i5 =>
    let party ←
      keygen.Committee.holder_party
        {
          holders := n,
          threshold := i,
          helpers := i1,
          corrupt := i2,
          lanes := i3,
          level := i4,
          shared := b
        } i5
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v party
    let s := alloc.vec.Vec.deref v1
    let i6 ← keygen.K_VALUES
    let levels1 ← keygen.half s true i6
    let s1 := alloc.vec.Vec.deref levels1
    let v2 ← keygen.elements s1 key.V_LEN
    let k1 ← alloc.vec.Vec.push k v2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) levels1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1.lasting party
    let keys1 ← alloc.vec.Vec.push keys a
    ok (cont (iter1, k1, keys1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_helper_key]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.make_helper_key_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (b : Bool) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (links1 : links.Links)
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (keys : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (links.Links × (alloc.vec.Vec (alloc.vec.Vec (extension.Ext
    11#usize))) × (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, k1, keys1) => keygen.Party.make_helper_key_loop0.body n i i1
      i2 i3 i4 b v links1 iter1 k1 keys1)
    (iter, k, keys)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_helper_key]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.make_helper_key_loop1.body
  (links1 : links.Links) (iter : core.ops.range.Range Std.Usize)
  (peers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done peers)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1.lasting a
    let peers1 ← alloc.vec.Vec.push peers a1
    ok (cont (iter1, peers1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_helper_key]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.make_helper_key_loop1
  (iter : core.ops.range.Range Std.Usize) (links1 : links.Links)
  (peers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, peers1) => keygen.Party.make_helper_key_loop1.body links1
      iter1 peers1)
    (iter, peers)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::make_helper_key]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.make_helper_key
  (self : keygen.Party) («public» : key.Public) :
  Result (core.result.Result key.HelperKey wire.Abort)
  := do
  let r ← keygen.Party.impl.links self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (extension.Ext 11#usize))
        self.committee.holders
    let keys :=
      alloc.vec.Vec.with_capacity (Array Std.U8 32#usize)
        self.committee.holders
    let (links1, k1, keys1) ←
      keygen.Party.make_helper_key_loop0
        { start := 0#usize, «end» := self.committee.holders }
        self.committee.holders self.committee.threshold self.committee.helpers
        self.committee.corrupt self.committee.lanes self.committee.level
        self.committee.shared self.dealt val k keys
    let peers :=
      alloc.vec.Vec.with_capacity (Array Std.U8 32#usize)
        self.committee.helpers
    let peers1 ←
      keygen.Party.make_helper_key_loop1
        { start := 0#usize, «end» := self.committee.helpers } links1 peers
    let o ← key.HelperKey.new «public» self.me k1 keys1 peers1
    core.option.Option.ok_or o wire.Abort.Rule
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.HelperKey (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some p =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (extension.Ext 11#usize))) v i
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) v1 p
    let s ← lift (Array.to_slice e)
    let points1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points s
    ok (cont (iter1, points1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (points : alloc.vec.Vec Std.U32) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, points1) => keygen.Party.hand_off_loop0_loop0.body v i iter1
      points1)
    (iter, points)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let points1 ←
      keygen.Party.hand_off_loop0_loop0
        { start := 0#usize, «end» := 256#usize } v points i
    ok (cont (iter1, points1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (points : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, points1) => keygen.Party.hand_off_loop0.body v iter1 points1)
    (iter, points)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop1.body
  (self : keygen.Party) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (links1 : links.Links) (seeds : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (streams : alloc.vec.Vec hash.Stream)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Stream)) (links.Links × (alloc.vec.Vec hash.Stream)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (links1, streams))
  | some s =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        seeds s
    let party ← self.committee.helpers + i1
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1.run party
    let s1 ← levels.stream a1 a levels.Use.Mask i party
    let streams1 ← alloc.vec.Vec.push streams s1
    ok (cont (iter1, streams1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop1
  (self : keygen.Party) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (links1 : links.Links)
  (seeds : alloc.vec.Vec Std.Usize) (streams : alloc.vec.Vec hash.Stream) :
  Result (links.Links × (alloc.vec.Vec hash.Stream))
  := do
  loop
    (fun (iter1, streams1) => keygen.Party.hand_off_loop1.body self i a links1
      seeds iter1 streams1)
    (iter, streams)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 3:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop2.body
  (points : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lists)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) rows j
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then
      let v1 := alloc.vec.Vec.with_capacity Std.U32 0#usize
      let lists1 ← alloc.vec.Vec.push lists v1
      ok (cont (iter1, lists1))
    else
      let i := alloc.vec.Vec.len points
      let v1 := alloc.vec.Vec.with_capacity Std.U32 i
      let lists1 ← alloc.vec.Vec.push lists v1
      ok (cont (iter1, lists1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 3:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop2
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, lists1) => keygen.Party.hand_off_loop2.body points rows iter1
      lists1)
    (iter, lists)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 5:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop3_loop0.body
  (iter : core.ops.range.Range Std.Usize) (streams : alloc.vec.Vec hash.Stream)
  (held : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Stream) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec hash.Stream) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, held))
  | some s =>
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        hash.Stream) streams s
    let (i, s2) ← hash.uniform s1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        held s
    let held1 := index_mut_back1 i
    let streams1 := index_mut_back s2
    ok (cont (iter1, streams1, held1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 5:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (streams : alloc.vec.Vec hash.Stream)
  (held : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec hash.Stream) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, streams1, held1) => keygen.Party.hand_off_loop3_loop0.body
      iter1 streams1 held1)
    (iter, streams, held)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 6:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop3_loop1.body
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (held : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lists)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) rows j
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then ok (cont (iter1, lists))
    else
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) lists j
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) rows j
      let s := alloc.vec.Vec.deref v2
      let s1 := alloc.vec.Vec.deref held
      let i ← pack.dot s s1
      let v3 ← alloc.vec.Vec.push v1 i
      let lists1 := index_mut_back v3
      ok (cont (iter1, lists1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 6:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop3_loop1
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (held : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, lists1) => keygen.Party.hand_off_loop3_loop1.body rows held
      iter1 lists1)
    (iter, lists)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 4:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop3.body
  (self : keygen.Party) (zero : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32)
  (streams : alloc.vec.Vec hash.Stream)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (held : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec hash.Stream) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, lists, held))
  | some v =>
    let (streams1, held1) ←
      keygen.Party.hand_off_loop3_loop0
        { start := 0#usize, «end» := self.committee.threshold } streams held
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        points v
    let s := alloc.vec.Vec.deref zero
    let s1 := alloc.vec.Vec.deref held1
    let i1 ← pack.dot s s1
    let i2 ← mldsa.ring.sub i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        points v
    let points1 := index_mut_back i2
    let lists1 ←
      keygen.Party.hand_off_loop3_loop1
        { start := 0#usize, «end» := self.committee.holders } rows lists held1
    ok (cont (iter1, points1, streams1, lists1, held1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 4:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop3
  (self : keygen.Party) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec Std.U32) (zero : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (streams : alloc.vec.Vec hash.Stream)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (held : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, points1, streams1, lists1, held1) =>
      keygen.Party.hand_off_loop3.body self zero rows iter1 points1 streams1
      lists1 held1)
    (iter, points, streams, lists, held)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop body 7:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.hand_off_loop4.body
  (self : keygen.Party) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (a2 : Array Std.U8 64#usize) (image1 : Slice Std.U8) (links1 : links.Links)
  (points : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : wire.Writer) (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let party ← self.committee.helpers + j
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1.run party
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) lists j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ← levels.pad a3 a levels.Use.MaskPad (i, party) s true
    let v2 := deref_mut_back s1
    let lists1 := index_mut_back v2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) lists1 j
    let s2 := alloc.vec.Vec.deref v3
    ct.open_slice core.marker.CopyU32 s2
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) lists1 j
    let s3 := alloc.vec.Vec.deref v4
    let w1 ← wire.Writer.values w s3
    let s4 := alloc.vec.Vec.deref v
    let s5 := alloc.vec.Vec.deref points
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) lists1 j
    let s6 := alloc.vec.Vec.deref v5
    let body ← keygen.hand_body image1 a1 s4 s5 s6
    let key1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1.lasting party
    let s7 := alloc.vec.Vec.deref body
    let a4 ← keygen.seal_mac key1 a (i, party) keygen.HAND_STAGE a2 s7
    let a5 ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a4
    let s8 ← lift (Array.to_slice a5)
    let w2 ← wire.Writer.bytes w1 s8
    ok (cont (iter1, w2, lists1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]: loop 7:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.hand_off_loop4
  (self : keygen.Party) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.U32) (a2 : Array Std.U8 64#usize)
  (image1 : Slice Std.U8) (w : wire.Writer) (links1 : links.Links)
  (points : alloc.vec.Vec Std.U32)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1, lists1) => keygen.Party.hand_off_loop4.body self i a a1 v
      a2 image1 links1 points iter1 w1 lists1)
    (iter, w, lists)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::hand_off]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.hand_off
  (self : keygen.Party) (image1 : Slice Std.U8) (w : wire.Writer) :
  Result ((core.result.Result Unit wire.Abort) × wire.Writer)
  := do
  let r ← keygen.Party.impl.links self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← keygen.Committee.handed self.committee
    let points := alloc.vec.Vec.with_capacity Std.U32 i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) self.s { «end» := key.N1 }
    let points1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points s
    let points2 ←
      keygen.Party.hand_off_loop0
        { start := 0#usize, «end» := self.committee.holders } self.sigma
        points1
    let seeds ←
      levels.mask_seeds self.committee.holders self.committee.threshold self.me
    let s1 := alloc.vec.Vec.deref seeds
    let (zero, rows) ← levels.mask_tables self.committee.holders s1
    let streams :=
      alloc.vec.Vec.with_capacity hash.Stream self.committee.threshold
    let (links1, streams1) ←
      keygen.Party.hand_off_loop1 self
        { start := 0#usize, «end» := self.committee.threshold } self.me
        self.run val seeds streams
    let lists :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32)
        self.committee.holders
    let lists1 ←
      keygen.Party.hand_off_loop2
        { start := 0#usize, «end» := self.committee.holders } points2 rows
        lists
    let held ←
      alloc.vec.from_elem core.clone.CloneU32 0#u32 self.committee.threshold
    let i1 := alloc.vec.Vec.len points2
    let (points3, lists2, held1) ←
      keygen.Party.hand_off_loop3 self { start := 0#usize, «end» := i1 }
        points2 zero rows streams1 lists1 held
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) held1
    let s2 := alloc.vec.Vec.deref points3
    ct.open_slice core.marker.CopyU32 s2
    let s3 ← lift (Array.to_slice self.rho)
    let w1 ← wire.Writer.bytes w s3
    let s4 := alloc.vec.Vec.deref self.t
    let w2 ← wire.Writer.values w1 s4
    let s5 ← lift (Array.to_slice self.dg)
    let w3 ← wire.Writer.bytes w2 s5
    let s6 := alloc.vec.Vec.deref points3
    let w4 ← wire.Writer.values w3 s6
    let w5 ←
      keygen.Party.hand_off_loop4 self
        { start := 0#usize, «end» := self.committee.holders } self.me 
        self.run self.rho self.t self.kid image1 w4 links1 points3 lists2
    ok (core.result.Result.Ok (), w5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame wire.Abort) residual
    ok (r1, w)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::last_message]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.last_message_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (image1 : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (w : wire.Writer) (links1 : links.Links) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer ×
    links.Links) wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some b =>
    let (links2, mac) ←
      if b = i
      then let mac1 := Array.repeat 32#usize 0#u8
           ok (links1, mac1)
      else
        do
        let a2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) links1.lasting b
        let s := alloc.vec.Vec.deref image1
        let mac1 ← keygen.seal_mac a2 a (i, b) keygen.KID_STAGE a1 s
        ok (links1, mac1)
    let a2 ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) mac
    let s ← lift (Array.to_slice a2)
    let w1 ← wire.Writer.bytes w s
    ok (cont (iter1, w1, links2))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::last_message]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.last_message_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (image1 : alloc.vec.Vec Std.U8) (w : wire.Writer) (links1 : links.Links) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1, links2) => keygen.Party.last_message_loop.body i a a1
      image1 iter1 w1 links2)
    (iter, w, links1)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::last_message]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.last_message
  (self : keygen.Party) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) wire.Abort)
  := do
  let r ← keygen.Party.image self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let w ← wire.Writer.new
    let s ← lift (Array.to_slice (Array.make 1#usize [ keygen.FINAL ]))
    let w1 ← wire.Writer.bytes w s
    let r1 ← keygen.Party.impl.links self
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let w2 ←
        keygen.Party.last_message_loop
          { start := 0#usize, «end» := self.committee.helpers } self.me
          self.run self.kid val w1 val1
      if self.committee.shared
      then let v ← wire.Writer.finish w2
           ok (core.result.Result.Ok v)
      else
        let s1 := alloc.vec.Vec.deref val
        let (r2, w3) ← keygen.Party.hand_off self s1 w2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v ← wire.Writer.finish w3
          ok (core.result.Result.Ok v)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::absorb]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.absorb
  (self : keygen.Party) (bytes : Slice Std.U8) : Result keygen.Party := do
  let s ←
    lift (Array.to_slice
      (Array.make 25#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8,
        45#u8, 99#u8, 111#u8, 109#u8, 109#u8, 111#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice self.dg)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, bytes ]))
  let a ← hash.digest s s2
  ok { self with dg := a }

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::products]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.impl.products_loop.body
  (sigmas : Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    let v ← Slice.index_usize sigmas i
    let v1 ←
      alloc.vec.CloneVec.clone (extension.Ext.Insts.CoreCloneClone 11#usize) v
    let kept1 ← alloc.vec.Vec.push kept v1
    ok (cont (iter1, kept1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::products]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.impl.products_loop
  (iter : core.ops.range.Range Std.Usize)
  (sigmas : Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  (kept : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, kept1) => keygen.Party.impl.products_loop.body sigmas iter1
      kept1)
    (iter, kept)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::products]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.products
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let (o, o1) := core.option.Option.take self.products
  let r ← core.option.Option.ok_or o wire.Abort.Step
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, helper) ←
      engine.Helper.round keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram val
        self.geo incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s ←
        engine.Helper.impl.step keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram
          helper
      let b ←
        core.cmp.PartialEq.ne.trait_default
          engine.Step.Insts.CoreCmpPartialEqStep s engine.Step.Passed
      if b
      then
        ok (core.result.Result.Ok val1,
          { self with products := (some helper) })
      else
        let batch ←
          engine.Helper.digest keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram
            helper
        let o2 ←
          engine.Helper.impl.program
            keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram helper
        let r2 ← core.option.Option.ok_or o2 wire.Abort.Step
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let sigmas ← keycircuit.Sigmas.sigmas val2
          let i := Slice.len sigmas
          if i != self.committee.holders
          then
            ok (core.result.Result.Err wire.Abort.Rule,
              { self with products := o1 })
          else
            let i1 := Slice.len sigmas
            let kept :=
              alloc.vec.Vec.with_capacity (alloc.vec.Vec (extension.Ext
                11#usize)) i1
            let i2 := Slice.len sigmas
            let kept1 ←
              keygen.Party.impl.products_loop { start := 0#usize, «end» := i2 }
                sigmas kept
            let s1 ← lift (Array.to_slice batch)
            let self1 ←
              keygen.Party.absorb { self with products := o1, sigma := kept1 }
                s1
            let o3 ← core.option.Option.as_ref self1.public
            let r3 ← core.option.Option.ok_or o3 wire.Abort.Step
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let pk ← alloc.vec.CloneVec.clone core.clone.CloneU8 val3.pk
              let s2 ←
                lift (Array.to_slice
                  (Array.make 15#usize [
                    103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8,
                    108#u8, 112#u8, 101#u8, 100#u8, 47#u8, 107#u8, 105#u8,
                    100#u8
                    ]))
              let s3 ← lift (Array.to_slice self1.run)
              let s4 ← lift (Array.to_slice self1.dg)
              let v ← keygen.Committee.bytes self1.committee
              let s5 := alloc.vec.Vec.deref v
              let s6 := alloc.vec.Vec.deref pk
              let s7 ←
                lift (Array.to_slice (Array.make 4#usize [ s3, s4, s5, s6 ]))
              let a ← hash.digest s2 s7
              let s8 := alloc.vec.Vec.deref self1.t
              let r4 ← keygen.public_of self1.rho s8 a self1.committee
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r5 ←
                  keygen.Party.make_helper_key { self1 with kid := a } val4
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  if self1.committee.shared
                  then
                    let s9 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
                        self1.s { «end» := key.N1 }
                    let s11 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s9
                    let sigma ←
                      alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
                        (extension.Ext.Insts.CoreCloneClone 11#usize))
                        self1.sigma
                    let r6 ←
                      keygen.Party.make_holder_key
                        { self1 with kid := a, helper_key := (some val5) } val4
                        s11 sigma
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue val6 =>
                      let r7 ←
                        keygen.Party.last_message
                          {
                            self1
                              with
                              «public» := (some val4),
                              kid := a,
                              holder_key := (some val6),
                              helper_key := (some val5)
                          }
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue val7 =>
                        core.mem.drop helper
                        let self2 ←
                          keygen.Party.forget_run
                            {
                              self1
                                with
                                «public» := (some val4),
                                kid := a,
                                holder_key := (some val6),
                                helper_key := (some val5)
                            }
                        ok (core.result.Result.Ok val7,
                          { self2 with step := keygen.Step.Final })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r8 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            wire.Abort) residual
                        ok (r8,
                          {
                            self1
                              with
                              «public» := (some val4),
                              kid := a,
                              holder_key := (some val6),
                              helper_key := (some val5)
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r7 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          wire.Abort) residual
                      ok (r7,
                        { self1 with kid := a, helper_key := (some val5) })
                  else
                    let r6 ←
                      keygen.Party.last_message
                        {
                          self1
                            with
                            «public» := (some val4),
                            kid := a,
                            helper_key := (some val5)
                        }
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue val6 =>
                      core.mem.drop helper
                      let self2 ←
                        keygen.Party.forget_run
                          {
                            self1
                              with
                              «public» := (some val4),
                              kid := a,
                              helper_key := (some val5)
                          }
                      ok (core.result.Result.Ok val6,
                        { self2 with step := keygen.Step.Final })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r7 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          wire.Abort) residual
                      ok (r7,
                        {
                          self1
                            with
                            «public» := (some val4),
                            kid := a,
                            helper_key := (some val5)
                        })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                      residual
                  ok (r6, { self1 with kid := a })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                    residual
                ok (r5, { self1 with kid := a })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                  residual
              ok (r4, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r3, { self with products := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, { self with products := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, { self with products := o1 })

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::slots]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.slots_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some i6 =>
    let i7 ←
      keygen.Committee.holder_party
        {
          holders := i,
          threshold := i1,
          helpers := i2,
          corrupt := i3,
          lanes := i4,
          level := i5,
          shared := b
        } i6
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v i7
    let s := alloc.vec.Vec.deref v1
    let i8 ← keygen.K_VALUES
    let shares ← keygen.half s false i8
    let s1 := alloc.vec.Vec.deref shares
    let v2 ← keycircuit.slots_of s1
    let k1 ← alloc.vec.Vec.push k v2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) shares
    ok (cont (iter1, k1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::slots]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.slots_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, k1) => keygen.Party.slots_loop.body i i1 i2 i3 i4 i5 b v iter1
      k1)
    (iter, k)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::slots]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.slots
  (self : keygen.Party) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let k :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (extension.Ext 11#usize))
      self.committee.holders
  keygen.Party.slots_loop { start := 0#usize, «end» := self.committee.holders }
    self.committee.holders self.committee.threshold self.committee.helpers
    self.committee.corrupt self.committee.lanes self.committee.level
    self.committee.shared self.dealt k

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::interpolate]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.interpolate_loop0_loop0.body
  (lists : Slice (alloc.vec.Vec Std.U32)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some a =>
    let v ← Slice.index_usize lists a
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        column a
    let column1 := index_mut_back i
    ok (cont (iter1, column1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::interpolate]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.interpolate_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lists : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, column1) => keygen.Party.interpolate_loop0_loop0.body lists c
      iter1 column1)
    (iter, column)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::interpolate]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.interpolate_loop0.body
  (self : keygen.Party) (lists : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (g : pack.Geometry)
  (out : alloc.vec.Vec Std.U32) (column : alloc.vec.Vec Std.U32) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Geometry ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool) ((alloc.vec.Vec
    Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fit))
  | some c =>
    let column1 ←
      keygen.Party.interpolate_loop0_loop0
        { start := 0#usize, «end» := self.committee.helpers } lists column c
    let (g1, fit1) ←
      if fit
      then
        do
        let s := alloc.vec.Vec.deref column1
        let fit2 ← pack.Geometry.fits g s g.h
        ok (g, fit2)
      else ok (g, false)
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) g1.to_lanes 0#usize
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref column1
    let i ← pack.dot s s1
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, g1, out1, column1, fit1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::interpolate]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.interpolate_loop0
  (self : keygen.Party) (iter : core.ops.range.Range Std.Usize)
  (g : pack.Geometry) (lists : Slice (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec Std.U32) (column : alloc.vec.Vec Std.U32) (fit : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, g1, out1, column1, fit1) =>
      keygen.Party.interpolate_loop0.body self lists iter1 g1 out1 column1
      fit1)
    (iter, g, out, column, fit)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::interpolate]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.interpolate
  (self : keygen.Party) (lists : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize)
  :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  let column ←
    alloc.vec.from_elem core.clone.CloneU32 0#u32 self.committee.helpers
  let (out1, fit) ←
    keygen.Party.interpolate_loop0 self { start := 0#usize, «end» := n }
      self.geo lists out column true
  if fit
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err wire.Abort.Fit)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::unseal]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.unseal_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, lists, macs, read))
  | some _ =>
    let (r1, r2) ← wire.Reader.values r n
    let (r3, r4) ← wire.Reader.short r2
    match r1 with
    | core.result.Result.Ok v =>
      match r3 with
      | core.result.Result.Ok mac =>
        let lists1 ← alloc.vec.Vec.push lists v
        let macs1 ← alloc.vec.Vec.push macs mac
        ok (cont (iter1, r4, lists1, macs1, read))
      | core.result.Result.Err _ => ok (cont (iter1, r4, lists, macs, false))
    | core.result.Result.Err _ => ok (cont (iter1, r4, lists, macs, false))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::unseal]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.unseal_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (r : wire.Reader)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) (read : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool)
  := do
  loop
    (fun (iter1, r1, lists1, macs1, read1) => keygen.Party.unseal_loop0.body n
      iter1 r1 lists1 macs1 read1)
    (iter, r, lists, macs, read)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::unseal]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.unseal_loop1.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (stage : Std.U32)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (links1 : links.Links) (ok1 : Bool)
  (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × links.Links × Bool ×
    (alloc.vec.Vec Std.U8)) (Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, all))
  | some a2 =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) lists a2
    let s := alloc.vec.Vec.deref v1
    let body ← hash.bytes_of s
    let (links2, ok2, iter2) ←
      if a2 = i
      then
        do
        let b : Bool ←
          if ok1
          then
            do
            let v2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U32)) lists a2
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v2 v
          else ok false
        ok (links1, b, iter1)
      else
        do
        let a3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) links1.lasting a2
        let s1 := alloc.vec.Vec.deref body
        let expected ← keygen.seal_mac a3 a (a2, i) stage a1 s1
        let b : Bool ←
          if ok1
          then
            do
            let a4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 32#usize)) macs a2
            let s2 ← lift (Array.to_slice a4)
            let s3 ← lift (Array.to_slice expected)
            wire.same s2 s3
          else ok false
        ok (links1, b, iter1)
    let s1 := alloc.vec.Vec.deref body
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s1
    ok (cont (iter2, links2, ok2, all1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::unseal]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.unseal_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (stage : Std.U32)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) (links1 : links.Links)
  (ok1 : Bool) (all : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, links2, ok2, all1) => keygen.Party.unseal_loop1.body i a a1 v
      stage lists macs iter1 links2 ok2 all1)
    (iter, links1, ok1, all)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::unseal]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.unseal
  (self : keygen.Party) (incoming : Slice Std.U8) (stage : Std.U32)
  (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    wire.Abort) × keygen.Party)
  := do
  let r ← wire.Reader.new incoming
  let lists :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) self.committee.helpers
  let macs :=
    alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) self.committee.helpers
  let (s, i, lists1, macs1, read) ←
    keygen.Party.unseal_loop0
      { start := 0#usize, «end» := self.committee.helpers } n r lists macs true
  if read
  then
    let r1 ← wire.Reader.end { bytes := s, «at» := i }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← keygen.Party.impl.links self
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← 3#usize * n
        let i2 ← i1 * self.committee.helpers
        let all := alloc.vec.Vec.with_capacity Std.U8 i2
        let (ok1, all1) ←
          keygen.Party.unseal_loop1
            { start := 0#usize, «end» := self.committee.helpers } self.me
            self.run self.dg self.sealed stage lists1 macs1 val true all
        if ok1
        then
          let s1 := alloc.vec.Vec.deref all1
          let self1 ← keygen.Party.absorb self s1
          ok (core.result.Result.Ok lists1, self1)
        else ok (core.result.Result.Err wire.Abort.Echo, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame
            wire.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame
          wire.Abort) residual
      ok (r2, self)
  else ok (core.result.Result.Err wire.Abort.Malformed, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::vector]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.vector
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let (r, self1) ← keygen.Party.unseal self incoming keygen.T_STAGE key.N2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let r1 ← keygen.Party.interpolate self1 s key.N2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 := alloc.vec.Vec.deref val1
      let a := Array.repeat 64#usize 0#u8
      let r2 ← keygen.public_of self1.rho s1 a self1.committee
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← keygen.Party.impl.links { self1 with t := val1 }
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              (Array Std.U8 32#usize)) val3.run
              { «end» := self1.committee.helpers }
          let keys ←
            alloc.slice.Slice.to_vec (core.clone.CloneArray 32#usize
              core.clone.CloneU8) s2
          let s3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              Std.U32) self1.s { «end» := key.N1 }
          let sigma ← key.sigma val2 s3
          let k ← keygen.Party.slots { self1 with t := val1 }
          let program ← keycircuit.Sigmas.new k sigma
          let h ←
            engine.Helper.new keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram
              self1.geo self1.me keys self1.run self1.products_task
              self1.products_nonce program
          let a1 ←
            Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) self1.products_nonce
          let s4 ← lift (Array.to_slice self1.products_task)
          let (r4, helper) ←
            engine.Helper.round keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram
              h self1.geo s4
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            ok (core.result.Result.Ok val4,
              {
                self1
                  with
                  step := keygen.Step.Products,
                  products := (some helper),
                  products_nonce := a1,
                  t := val1,
                  «public» := (some val2)
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
                residual
            ok (r5, { self1 with products_nonce := a1, t := val1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r4, { self1 with t := val1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r3, { self1 with t := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::seal]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.seal_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (stage : Std.U32) (body : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (w : wire.Writer)
  (links1 : links.Links) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer ×
    links.Links) wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some b =>
    let (links2, mac) ←
      if b = i
      then let mac1 := Array.repeat 32#usize 0#u8
           ok (links1, mac1)
      else
        do
        let a2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) links1.lasting b
        let s := alloc.vec.Vec.deref body
        let mac1 ← keygen.seal_mac a2 a (i, b) stage a1 s
        ok (links1, mac1)
    let a2 ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) mac
    let s ← lift (Array.to_slice a2)
    let w1 ← wire.Writer.bytes w s
    ok (cont (iter1, w1, links2))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::seal]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.seal_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (stage : Std.U32)
  (body : alloc.vec.Vec Std.U8) (w : wire.Writer) (links1 : links.Links) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1, links2) => keygen.Party.seal_loop.body i a a1 stage body
      iter1 w1 links2)
    (iter, w, links1)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::seal]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.seal
  (self : keygen.Party) (stage : Std.U32) (points : alloc.vec.Vec Std.U32) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let s := alloc.vec.Vec.deref points
  ct.open_slice core.marker.CopyU32 s
  let s1 := alloc.vec.Vec.deref points
  let body ← hash.bytes_of s1
  let w ← wire.Writer.new
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ keygen.SEAL ]))
  let w1 ← wire.Writer.bytes w s2
  let s3 := alloc.vec.Vec.deref points
  let w2 ← wire.Writer.values w1 s3
  let r ← keygen.Party.impl.links self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let w3 ←
      keygen.Party.seal_loop
        { start := 0#usize, «end» := self.committee.helpers } self.me 
        self.run self.dg stage body w2 val
    let v ← wire.Writer.finish w3
    ok (core.result.Result.Ok v, { self with sealed := points })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::rho]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.impl.rho_loop0.body
  (bytes : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.Party) (small : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Party × Bool)
    (keygen.Party × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, small))
  | some b =>
    let small1 : Bool ←
      if small
      then
        do
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            bytes b
        ok (i < 256#u32)
      else ok false
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) bytes
        b
    let i1 ← lift (UScalar.cast .U8 i)
    let a ← Array.update self.rho b i1
    ok (cont (iter1, { self with rho := a }, small1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::rho]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.impl.rho_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Party)
  (bytes : alloc.vec.Vec Std.U32) (small : Bool) :
  Result (keygen.Party × Bool)
  := do
  loop
    (fun (iter1, self1, small1) => keygen.Party.impl.rho_loop0.body bytes iter1
      self1 small1)
    (iter, self, small)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::rho]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.impl.rho_loop1.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) t c
    let i1 ← key.N1 + c
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ← mldsa.ring.add i i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) t
        c
    let t1 := index_mut_back i3
    ok (cont (iter1, t1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::rho]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.impl.rho_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (t : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, t1) => keygen.Party.impl.rho_loop1.body v iter1 t1)
    (iter, t)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::rho]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.rho
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let (r, self1) ← keygen.Party.unseal self incoming keygen.RHO_STAGE 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let r1 ← keygen.Party.interpolate self1 s 32#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (self2, small) ←
        keygen.Party.impl.rho_loop0 { start := 0#usize, «end» := 32#usize }
          self1 val1 true
      if small
      then
        let (a, whole) ← mldsa.sample.try_expand_a key.SET self2.rho
        if whole
        then
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              Std.U32) self2.s { «end» := key.N1 }
          let t ← shows.apply a s1
          let t1 ←
            keygen.Party.impl.rho_loop1 { start := 0#usize, «end» := key.N2 }
              self2.s t
          keygen.Party.seal { self2 with step := keygen.Step.Vector }
            keygen.T_STAGE t1
        else ok (core.result.Result.Err wire.Abort.Rule, self2)
      else ok (core.result.Result.Err wire.Abort.Rule, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::form]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.form
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let i ← 2#usize * levels.BLIND
  let r ← keygen.read_lists incoming self.committee.helpers i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) val self.me
    let b ←
      alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v self.opened
    if b
    then ok (core.result.Result.Err wire.Abort.Echo, self)
    else
      let v1 ← levels.level_places self.committee.level
      let s := alloc.vec.Vec.deref v1
      let to_levels ← levels.to_places self.committee.helpers s
      let s1 := alloc.vec.Vec.deref val
      let s2 := alloc.vec.Vec.deref to_levels
      let r1 ← levels.test self.geo s1 self.committee.level s2
      match r1 with
      | core.result.Result.Ok _ =>
        let self1 ← keygen.Party.absorb self incoming
        let points ←
          alloc.vec.CloneVec.clone core.clone.CloneU32 self1.rho_points
        keygen.Party.seal { self1 with step := keygen.Step.Rho }
          keygen.RHO_STAGE points
      | core.result.Result.Err r2 =>
        match r2 with
        | levels.Refusal.Degree =>
          ok (core.result.Result.Err wire.Abort.Fit, self)
        | levels.Refusal.Lane =>
          ok (core.result.Result.Err wire.Abort.Check, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::open]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.open
  (self : keygen.Party) (points : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × keygen.Party)
  := do
  let s := alloc.vec.Vec.deref points
  ct.open_slice core.marker.CopyU32 s
  let w ← wire.Writer.new
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ keygen.OPEN ]))
  let w1 ← wire.Writer.bytes w s1
  let s2 := alloc.vec.Vec.deref points
  let w2 ← wire.Writer.values w1 s2
  let v ← wire.Writer.finish w2
  ok (v, { self with opened := points })

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::coin_echo]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.coin_echo_loop.body
  (c : keygen.Committee) (iter : core.ops.range.Range Std.Usize)
  (keyed : alloc.vec.Vec Std.Usize) (blinds : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keyed, blinds))
  | some d =>
    let b ← keygen.Committee.is_holder c d
    if b
    then
      let i ← keygen.K_VALUES
      let keyed1 ← alloc.vec.Vec.push keyed i
      let b1 ← keygen.Committee.is_helper c d
      let blinds1 ← alloc.vec.Vec.push blinds b1
      ok (cont (iter1, keyed1, blinds1))
    else
      let keyed1 ← alloc.vec.Vec.push keyed 0#usize
      let b1 ← keygen.Committee.is_helper c d
      let blinds1 ← alloc.vec.Vec.push blinds b1
      ok (cont (iter1, keyed1, blinds1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::coin_echo]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.coin_echo_loop
  (iter : core.ops.range.Range Std.Usize) (c : keygen.Committee)
  (keyed : alloc.vec.Vec Std.Usize) (blinds : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, keyed1, blinds1) => keygen.Party.coin_echo_loop.body c iter1
      keyed1 blinds1)
    (iter, keyed, blinds)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::coin_echo]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.coin_echo
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let (r, self1) ←
    keygen.Party.unseal self incoming keygen.FORM_COIN_STAGE 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let n ← keygen.Committee.parties self1.committee
    let keyed := alloc.vec.Vec.with_capacity Std.Usize n
    let blinds := alloc.vec.Vec.with_capacity Bool n
    let (keyed1, blinds1) ←
      keygen.Party.coin_echo_loop { start := 0#usize, «end» := n }
        self1.committee keyed blinds
    let s := alloc.vec.Vec.deref self1.dealt
    let s1 := alloc.vec.Vec.deref keyed1
    let s2 := alloc.vec.Vec.deref blinds1
    let (share, level) ← levels.combination self1.form_coin s s1 s2
    let i ← 2#usize * levels.BLIND
    let points := alloc.vec.Vec.with_capacity Std.U32 i
    let s3 ← lift (Array.to_slice share)
    let points1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points s3
    let s4 ← lift (Array.to_slice level)
    let points2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points1 s4
    let (v, self2) ←
      keygen.Party.open { self1 with step := keygen.Step.Form } points2
    ok (core.result.Result.Ok v, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::keygen::uniform_array]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.uniform_array_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : hash.Stream)
  (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream × (Array
    Std.U32 16#usize)) ((Array Std.U32 16#usize) × hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, s))
  | some i =>
    let (i1, s1) ← hash.uniform s
    let a ← Array.update out i i1
    ok (cont (iter1, s1, a))

/-- [gyre_helped::keygen::uniform_array]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.uniform_array_loop
  (iter : core.ops.range.Range Std.Usize) (s : hash.Stream)
  (out : Array Std.U32 16#usize) :
  Result ((Array Std.U32 16#usize) × hash.Stream)
  := do
  loop
    (fun (iter1, s1, out1) => keygen.uniform_array_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [gyre_helped::keygen::uniform_array]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.uniform_array
  (s : hash.Stream) : Result ((Array Std.U32 16#usize) × hash.Stream) := do
  let out := Array.repeat 16#usize 0#u32
  keygen.uniform_array_loop { start := 0#usize, «end» := 16#usize } s out

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::coin]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.coin
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let r ← keygen.read_lists incoming self.committee.helpers keycircuit.COINS
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) val self.me
    let b ←
      alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v self.opened
    if b
    then ok (core.result.Result.Err wire.Abort.Echo, self)
    else
      let s := alloc.vec.Vec.deref val
      let r1 ← keygen.Party.interpolate self s keycircuit.COINS
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let self1 ← keygen.Party.absorb self incoming
        let s1 ←
          lift (Array.to_slice
            (Array.make 21#usize [
              103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
              112#u8, 101#u8, 100#u8, 47#u8, 102#u8, 111#u8, 114#u8, 109#u8,
              45#u8, 99#u8, 111#u8, 105#u8, 110#u8
              ]))
        let s2 ← lift (Array.to_slice self1.dg)
        let s3 := alloc.vec.Vec.deref val1
        let v1 ← hash.bytes_of s3
        let s4 := alloc.vec.Vec.deref v1
        let s5 ← lift (Array.to_slice (Array.make 2#usize [ s2, s4 ]))
        let s6 ← hash.stream s1 s5
        let (a, _) ← keygen.uniform_array s6
        keygen.Party.seal
          { self1 with step := keygen.Step.CoinEcho, form_coin := a }
          keygen.FORM_COIN_STAGE (alloc.vec.Vec.new Std.U32)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::circuit]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.impl.circuit
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let (o, o1) := core.option.Option.take self.circuit
  let r ← core.option.Option.ok_or o wire.Abort.Step
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, helper) ←
      engine.Helper.round keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram
        val self.geo incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s ←
        engine.Helper.impl.step
          keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram helper
      let b ←
        core.cmp.PartialEq.ne.trait_default
          engine.Step.Insts.CoreCmpPartialEqStep s engine.Step.Passed
      if b
      then
        ok (core.result.Result.Ok val1, { self with circuit := (some helper) })
      else
        let batch ←
          engine.Helper.digest
            keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram helper
        let o2 ←
          engine.Helper.impl.program
            keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram helper
        let r2 ← core.option.Option.ok_or o2 wire.Abort.Step
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b1 ← keycircuit.KeyCircuit.impl.void val2
          if b1
          then
            ok (core.result.Result.Err wire.Abort.Rule,
              { self with circuit := o1 })
          else
            let s1 ← keycircuit.KeyCircuit.impl.s val2
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
            let s2 ← keycircuit.KeyCircuit.impl.rho val2
            let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s2
            let s3 ← keycircuit.KeyCircuit.coins val2
            let coins ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
            let s4 ← lift (Array.to_slice batch)
            let self1 ←
              keygen.Party.absorb
                { self with circuit := o1, s := v, rho_points := v1 } s4
            let (v2, self2) ←
              keygen.Party.open { self1 with step := keygen.Step.Coin } coins
            ok (core.result.Result.Ok v2, self2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r3, { self with circuit := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, { self with circuit := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, { self with circuit := o1 })

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::batch_task]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.batch_task
  (self : keygen.Party) (what : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8,
        45#u8, 98#u8, 97#u8, 116#u8, 99#u8, 104#u8
        ]))
  let s1 ← lift (Array.to_slice self.run)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, what ]))
  hash.short s s2

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::points_from]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.points_from
  (self : keygen.Party) (p : Std.Usize) (sent : alloc.vec.Vec Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let r ← keygen.Party.impl.links self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let key1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) val.run p
    let v ← keygen.Committee.seeds self.committee p
    let s := alloc.vec.Vec.deref v
    let b ← levels.is_seeded s self.me
    if b
    then
      let i ← keygen.Committee.dealt_values self.committee p
      let v1 ← levels.from_streams key1 self.run (p, self.me) i
      ok (core.result.Result.Ok v1)
    else
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sent)
      let s2 ← levels.pad key1 self.run levels.Use.Pad (p, self.me) s1 false
      let sent1 := deref_mut_back s2
      ok (core.result.Result.Ok sent1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::take_dealing]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.take_dealing
  (self : keygen.Party) (r : wire.Reader) (p : Std.Usize) :
  Result ((core.result.Result Unit wire.Abort) × keygen.Party × wire.Reader)
  := do
  let i ← keygen.Committee.sent self.committee p self.me
  let (r1, r2) ← wire.Reader.values r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if p != self.me
    then
      let r3 ← keygen.Party.points_from self p val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) self.dealt p
        let v := index_mut_back val1
        ok (core.result.Result.Ok (), { self with dealt := v }, r2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame wire.Abort) residual
        ok (r4, self, r2)
    else ok (core.result.Result.Ok (), self, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame wire.Abort) residual
    ok (r3, self, r2)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::deals]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.deals_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Party)
  (r : wire.Reader) (going : Bool) (why : wire.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Party ×
    wire.Reader × Bool × wire.Abort) (keygen.Party × (Slice Std.U8) × Std.Usize
    × Bool × wire.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, r.bytes, r.at, going, why))
  | some p =>
    if going
    then
      let (r1, self1, r2) ← keygen.Party.take_dealing self r p
      match r1 with
      | core.result.Result.Ok _ => ok (cont (iter1, self1, r2, true, why))
      | core.result.Result.Err e => ok (cont (iter1, self1, r2, false, e))
    else ok (cont (iter1, self, r, false, why))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::deals]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.deals_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Party)
  (r : wire.Reader) (going : Bool) (why : wire.Abort) :
  Result (keygen.Party × (Slice Std.U8) × Std.Usize × Bool × wire.Abort)
  := do
  loop
    (fun (iter1, self1, r1, going1, why1) => keygen.Party.deals_loop.body iter1
      self1 r1 going1 why1)
    (iter, self, r, going, why)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::deals]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.deals
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let n ← keygen.Committee.parties self.committee
  let r ← wire.Reader.new incoming
  let (self1, s, i, going, why) ←
    keygen.Party.deals_loop { start := 0#usize, «end» := n } self r true
      wire.Abort.Malformed
  if going
  then
    let r1 ← wire.Reader.end { bytes := s, «at» := i }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← keygen.Party.impl.links self1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            (Array Std.U8 32#usize)) val.run
            { «end» := self.committee.helpers }
        let keys ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 32#usize
            core.clone.CloneU8) s1
        let s2 ←
          lift (Array.to_slice
            (Array.make 7#usize [
              99#u8, 105#u8, 114#u8, 99#u8, 117#u8, 105#u8, 116#u8
              ]))
        let task ← keygen.Party.batch_task self1 s2
        let s3 ←
          lift (Array.to_slice
            (Array.make 22#usize [
              103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
              112#u8, 101#u8, 100#u8, 47#u8, 110#u8, 111#u8, 110#u8, 99#u8,
              101#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
              ]))
        let s4 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self1.seed ()
        let s5 ← lift (Array.to_slice task)
        let s6 ← lift (Array.to_slice (Array.make 2#usize [ s4, s5 ]))
        let nonce ← hash.short s3 s6
        let s7 ←
          lift (Array.to_slice
            (Array.make 8#usize [
              112#u8, 114#u8, 111#u8, 100#u8, 117#u8, 99#u8, 116#u8, 115#u8
              ]))
        let products ← keygen.Party.batch_task self1 s7
        let s8 ←
          lift (Array.to_slice
            (Array.make 22#usize [
              103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
              112#u8, 101#u8, 100#u8, 47#u8, 110#u8, 111#u8, 110#u8, 99#u8,
              101#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
              ]))
        let s9 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self1.seed ()
        let s10 ← lift (Array.to_slice products)
        let s11 ← lift (Array.to_slice (Array.make 2#usize [ s9, s10 ]))
        let a ← hash.short s8 s11
        let a1 ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) self1.seed
        let kc ← keycircuit.KeyCircuit.new
        let h ←
          engine.Helper.new keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram
            self1.geo self1.me keys self1.run task nonce kc
        let s12 ← lift (Array.to_slice task)
        let (r3, helper) ←
          engine.Helper.round
            keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram h self1.geo s12
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok val1,
            {
              self1
                with
                seed := a1,
                step := keygen.Step.Circuit,
                circuit := (some helper),
                products_nonce := a,
                products_task := products
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r4,
            {
              self1
                with
                seed := a1, products_nonce := a, products_task := products
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self1)
  else ok (core.result.Result.Err why, self1)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::deal]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.Party.deal_loop.body
  (m : Std.Usize) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (dealt : levels.Dealt)
  (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × levels.Dealt × wire.Writer) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × wire.Writer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, w))
  | some b =>
    if b < m
    then
      if b = i
      then
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) dealt.points b
        let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v2
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v1 b
        let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let w1 ← wire.Writer.values w s
        let v4 := index_mut_back v3
        ok (cont (iter1, v4, dealt, w1))
      else
        if b < m
        then
          let a1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 32#usize)) v b
          let (v2, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U32)) dealt.points b
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
          let s1 ← levels.pad a1 a levels.Use.Pad (i, b) s true
          let v3 := deref_mut_back s1
          let v4 := index_mut_back v3
          let v5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U32)) v4 b
          let s2 := alloc.vec.Vec.deref v5
          ct.open_slice core.marker.CopyU32 s2
          let v6 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U32)) v4 b
          let s3 := alloc.vec.Vec.deref v6
          let w1 ← wire.Writer.values w s3
          ok (cont (iter1, v1, { points := v4 }, w1))
        else
          let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
          let w1 ← wire.Writer.values w s
          ok (cont (iter1, v1, dealt, w1))
    else
      if b < m
      then
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v b
        let (v2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) dealt.points b
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
        let s1 ← levels.pad a1 a levels.Use.Pad (i, b) s true
        let v3 := deref_mut_back s1
        let v4 := index_mut_back v3
        let v5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v4 b
        let s2 := alloc.vec.Vec.deref v5
        ct.open_slice core.marker.CopyU32 s2
        let v6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v4 b
        let s3 := alloc.vec.Vec.deref v6
        let w1 ← wire.Writer.values w s3
        ok (cont (iter1, v1, { points := v4 }, w1))
      else
        let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
        let w1 ← wire.Writer.values w s
        ok (cont (iter1, v1, dealt, w1))

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::deal]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.Party.deal_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (dealt : levels.Dealt)
  (w : wire.Writer) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × wire.Writer)
  := do
  loop
    (fun (iter1, v2, dealt1, w1) => keygen.Party.deal_loop.body m i a v1 iter1
      v2 dealt1 w1)
    (iter, v, dealt, w)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::deal]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.deal
  (self : keygen.Party) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let n ← keygen.Committee.parties self.committee
  let v ← keygen.Committee.seeds self.committee self.me
  let form ← levels.Form.new self.committee.helpers self.committee.level v
  let o ← core.option.Option.as_ref self.links
  let r ← core.option.Option.ok_or o wire.Abort.Step
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        Std.U8 32#usize)) val.run { «end» := self.committee.helpers }
    let s1 := alloc.vec.Vec.deref self.values
    let dealt ← levels.deal form s self.run self.me s1
    let v1 ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
        (alloc.vec.Vec.new Std.U32) n
    let w ← wire.Writer.new
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ keygen.DEAL ]))
    let w1 ← wire.Writer.bytes w s2
    let w2 ← wire.Writer.number w1 n
    let (v2, w3) ←
      keygen.Party.deal_loop { start := 0#usize, «end» := n }
        self.committee.helpers self.me self.run v1 val.run dealt w2
    let v3 ← wire.Writer.finish w3
    ok (core.result.Result.Ok v3, { self with dealt := v2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::ciphers]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.ciphers
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let (o, o1) := core.option.Option.take self.linking
  let r ← core.option.Option.ok_or o wire.Abort.Step
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, _) ← links.Linking.third val incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, self1) ←
        keygen.Party.deal { self with linking := o1, links := (some val1) }
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let b ← keygen.Committee.is_helper self1.committee self1.me
        let a ←
          if b
          then ok self1.seed
          else
            Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) self1.seed
        let b1 ← keygen.Committee.is_helper self1.committee self1.me
        if b1
        then
          ok (core.result.Result.Ok val2,
            { self1 with seed := a, step := keygen.Step.Deals })
        else
          ok (core.result.Result.Ok val2,
            { self1 with seed := a, step := keygen.Step.Final })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, { self with linking := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, { self with linking := o1 })

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::keys]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.keys
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let (o, o1) := core.option.Option.take self.linking
  let r ← core.option.Option.ok_or o wire.Abort.Step
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (body, linking) ← links.Linking.second val incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch body
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1
      ct.open_slice core.marker.CopyU8 s
      let s1 := alloc.vec.Vec.deref val1
      let v ← keygen.tagged keygen.LINK_SECOND s1
      ok (core.result.Result.Ok v,
        { self with step := keygen.Step.Ciphers, linking := (some linking) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r1, { self with linking := (some linking) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, { self with linking := o1 })

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::start]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.start
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let s ← lift (Array.to_slice self.task)
  let b ← wire.same incoming s
  if b
  then
    let (o, o1) := core.option.Option.take self.linking
    let r ← core.option.Option.ok_or o wire.Abort.Step
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (body, linking) ← links.Linking.first val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch body
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 := alloc.vec.Vec.deref val1
        let v ← keygen.tagged keygen.LINK_FIRST s1
        ok (core.result.Result.Ok v,
          { self with step := keygen.Step.Keys, linking := (some linking) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r1, { self with linking := (some linking) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r1, { self with linking := o1 })
  else ok (core.result.Result.Err wire.Abort.Rule, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::dispatch]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.dispatch
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  match self.step with
  | keygen.Step.Start => keygen.Party.start self incoming
  | keygen.Step.Keys => keygen.Party.keys self incoming
  | keygen.Step.Ciphers => keygen.Party.ciphers self incoming
  | keygen.Step.Deals => keygen.Party.deals self incoming
  | keygen.Step.Circuit => keygen.Party.impl.circuit self incoming
  | keygen.Step.Coin => keygen.Party.coin self incoming
  | keygen.Step.CoinEcho => keygen.Party.coin_echo self incoming
  | keygen.Step.Form => keygen.Party.form self incoming
  | keygen.Step.Rho => keygen.Party.impl.rho self incoming
  | keygen.Step.Vector => keygen.Party.vector self incoming
  | keygen.Step.Products => keygen.Party.impl.products self incoming
  | keygen.Step.Final => keygen.Party.last self incoming
  | keygen.Step.Done => ok (core.result.Result.Err wire.Abort.Step, self)
  | keygen.Step.Failed => ok (core.result.Result.Err wire.Abort.Step, self)

/-- [gyre_helped::keygen::{gyre_helped::keygen::Party}::round]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.Party.round
  (self : keygen.Party) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    keygen.Party)
  := do
  let b ← keygen.Step.Insts.CoreCmpPartialEqStep.eq self.step keygen.Step.Done
  if b
  then ok (core.result.Result.Err wire.Abort.Step, self)
  else
    let (result, self1) ← keygen.Party.dispatch self incoming
    let b1 ← core.result.Result.is_err result
    if b1
    then
      let self2 ←
        keygen.Party.forget_run { self1 with step := keygen.Step.Failed }
      ok (result,
        { self2 with links := none, holder_key := none, helper_key := none })
    else ok (result, self1)

/-- [gyre_helped::keygen::first_message]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.first_message_loop.body
  (task : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let s ← lift (Array.to_slice task)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out (some v)
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::first_message]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.first_message_loop
  (iter : core.ops.range.Range Std.Usize) (task : Array Std.U8 32#usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => keygen.first_message_loop.body task iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::first_message]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.first_message
  (committee : keygen.Committee) (task : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  let b ← keygen.Committee.valid committee
  if b
  then
    let i ← keygen.Committee.parties committee
    let out := alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec Std.U8)) i
    let i1 ← keygen.Committee.parties committee
    keygen.first_message_loop { start := 0#usize, «end» := i1 } task out
  else ok (alloc.vec.Vec.new (Option (alloc.vec.Vec Std.U8)))

/-- [gyre_helped::keygen::read_hand]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.read_hand_loop.body
  (len : Std.Usize) (seeds : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (tags : alloc.vec.Vec (Array Std.U8 32#usize)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, lists, tags, ok1))
  | some j =>
    let s := alloc.vec.Vec.deref seeds
    let b ← levels.is_seeded s j
    if b
    then
      let (r1, r2) ← wire.Reader.values r 0#usize
      let (r3, r4) ← wire.Reader.short r2
      match r1 with
      | core.result.Result.Ok list =>
        match r3 with
        | core.result.Result.Ok tag =>
          let lists1 ← alloc.vec.Vec.push lists list
          let tags1 ← alloc.vec.Vec.push tags tag
          ok (cont (iter1, r4, lists1, tags1, ok1))
        | core.result.Result.Err _ => ok (cont (iter1, r4, lists, tags, false))
      | core.result.Result.Err _ => ok (cont (iter1, r4, lists, tags, false))
    else
      let (r1, r2) ← wire.Reader.values r len
      let (r3, r4) ← wire.Reader.short r2
      match r1 with
      | core.result.Result.Ok list =>
        match r3 with
        | core.result.Result.Ok tag =>
          let lists1 ← alloc.vec.Vec.push lists list
          let tags1 ← alloc.vec.Vec.push tags tag
          ok (cont (iter1, r4, lists1, tags1, ok1))
        | core.result.Result.Err _ => ok (cont (iter1, r4, lists, tags, false))
      | core.result.Result.Err _ => ok (cont (iter1, r4, lists, tags, false))

/-- [gyre_helped::keygen::read_hand]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.read_hand_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader) (len : Std.Usize)
  (seeds : alloc.vec.Vec Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (tags : alloc.vec.Vec (Array Std.U8 32#usize)) (ok1 : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool)
  := do
  loop
    (fun (iter1, r1, lists1, tags1, ok2) => keygen.read_hand_loop.body len
      seeds iter1 r1 lists1 tags1 ok2)
    (iter, r, lists, tags, ok1)

/-- [gyre_helped::keygen::read_hand]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.read_hand
  (committee : keygen.Committee) (a : Std.Usize) (r : wire.Reader) :
  Result ((core.result.Result keygen.HandOff wire.Abort) × wire.Reader)
  := do
  let len ← keygen.Committee.handed committee
  let seeds ← levels.mask_seeds committee.holders committee.threshold a
  let (r1, r2) ← wire.Reader.values r len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let lists :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) committee.holders
    let tags :=
      alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) committee.holders
    let (s, i, lists1, tags1, ok1) ←
      keygen.read_hand_loop { start := 0#usize, «end» := committee.holders } r2
        len seeds lists tags true
    if ok1
    then
      ok (core.result.Result.Ok
        { points := val, lists := lists1, tags := tags1 },
        { bytes := s, «at» := i })
    else
      ok (core.result.Result.Err wire.Abort.Malformed,
        { bytes := s, «at» := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.HandOff (core.convert.FromSame wire.Abort) residual
    ok (r3, r2)

/-- [gyre_helped::keygen::read_final]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.read_final
  (committee : keygen.Committee) (a : Std.Usize) (bytes : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec (Array Std.U8 32#usize)) ×
    keygen.HandOff) wire.Abort)
  := do
  let r ← wire.Reader.new bytes
  let (r1, r2) ← keygen.read_macs r committee.helpers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if committee.shared
    then
      let r3 ← wire.Reader.end r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (val,
          {
            points := (alloc.vec.Vec.new Std.U32),
            lists := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
            tags := (alloc.vec.Vec.new (Array Std.U8 32#usize))
          }))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (Array Std.U8 32#usize)) × keygen.HandOff)
          (core.convert.FromSame wire.Abort) residual
    else
      let (r3, r4) ← wire.Reader.short r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r5, r6) ← wire.Reader.values r4 key.N2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r7, r8) ← wire.Reader.digest r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r9, r10) ← keygen.read_hand committee a r8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let r11 ← wire.Reader.end r10
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (val, val1))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((alloc.vec.Vec (Array Std.U8 32#usize)) × keygen.HandOff)
                  (core.convert.FromSame wire.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec (Array Std.U8 32#usize)) × keygen.HandOff)
                (core.convert.FromSame wire.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec (Array Std.U8 32#usize)) × keygen.HandOff)
              (core.convert.FromSame wire.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec (Array Std.U8 32#usize)) × keygen.HandOff)
            (core.convert.FromSame wire.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (Array Std.U8 32#usize)) × keygen.HandOff)
          (core.convert.FromSame wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec (Array Std.U8 32#usize)) × keygen.HandOff)
      (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::same_tag]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.same_tag_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (tag : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some p =>
    let (iter2, ok1) ←
      if p < count
      then
        do
        let v ← Slice.index_usize replies p
        let b ← alloc.vec.Vec.is_empty Global v
        let b1 : Bool ←
          if b
          then ok false
          else
            do
            let v1 ← Slice.index_usize replies p
            let i ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U8) v1 0#usize
            ok (i = tag)
        ok (iter1, b1)
      else
        do
        let v ← Slice.index_usize replies p
        let ok2 ← alloc.vec.Vec.is_empty Global v
        ok (iter1, ok2)
    if all
    then ok (cont (iter2, ok1))
    else ok (cont (iter2, false))

/-- [gyre_helped::keygen::same_tag]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.same_tag_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (tag : Std.U8)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => keygen.same_tag_loop.body replies count tag iter1
      all1)
    (iter, all)

/-- [gyre_helped::keygen::same_tag]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.same_tag
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (tag : Std.U8) :
  Result (core.result.Result Unit wire.Abort)
  := do
  let i := Slice.len replies
  let all ←
    keygen.same_tag_loop { start := 0#usize, «end» := i } replies count tag
      true
  if all
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::keygen::route_final]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_final_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (m : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (hands : alloc.vec.Vec keygen.HandOff) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 32#usize))) × (alloc.vec.Vec keygen.HandOff) ×
    Bool) ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec keygen.HandOff) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (macs, hands, ok1))
  | some a =>
    let v ← Slice.index_usize replies a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 1#usize }
    let r ←
      keygen.read_final
        {
          holders := i,
          threshold := i1,
          helpers := m,
          corrupt := i2,
          lanes := i3,
          level := i4,
          shared := b
        } a s
    match r with
    | core.result.Result.Ok p =>
      let (row, hand) := p
      let macs1 ← alloc.vec.Vec.push macs row
      let hands1 ← alloc.vec.Vec.push hands hand
      ok (cont (iter1, macs1, hands1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, macs, hands, false))

/-- [gyre_helped::keygen::route_final]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_final_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (m : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) 
  (b : Bool) (replies : Slice (alloc.vec.Vec Std.U8))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (hands : alloc.vec.Vec keygen.HandOff) (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec keygen.HandOff) × Bool)
  := do
  loop
    (fun (iter1, macs1, hands1, ok2) => keygen.route_final_loop0.body i i1 m i2
      i3 i4 b replies iter1 macs1 hands1 ok2)
    (iter, macs, hands, ok1)

/-- [gyre_helped::keygen::route_final]: loop body 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_final_loop1_loop0.body
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some a =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 32#usize))) macs a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v b
    let s ← lift (Array.to_slice a1)
    let message1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message s
    ok (cont (iter1, message1))

/-- [gyre_helped::keygen::route_final]: loop 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_final_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (b : Std.Usize) (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => keygen.route_final_loop1_loop0.body macs b iter1
      message1)
    (iter, message)

/-- [gyre_helped::keygen::route_final]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_final_loop1.body
  (committee : keygen.Committee)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← 32#usize * committee.helpers
    let message := alloc.vec.Vec.with_capacity Std.U8 i
    let message1 ←
      keygen.route_final_loop1_loop0
        { start := 0#usize, «end» := committee.helpers } macs b message
    let out1 ← alloc.vec.Vec.push out (some message1)
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::route_final]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_final_loop1
  (committee : keygen.Committee) (iter : core.ops.range.Range Std.Usize)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => keygen.route_final_loop1.body committee macs iter1
      out1)
    (iter, out)

/-- [gyre_helped::keygen::route_final]: loop body 4:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_final_loop2_loop0.body
  (hands : alloc.vec.Vec keygen.HandOff) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some a =>
    let ho ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.HandOff) hands a
    let s := alloc.vec.Vec.deref ho.points
    let w1 ← wire.Writer.values w s
    let ho1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.HandOff) hands a
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) ho1.lists j
    let s1 := alloc.vec.Vec.deref v
    let w2 ← wire.Writer.values w1 s1
    let ho2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.HandOff) hands a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) ho2.tags j
    let s2 ← lift (Array.to_slice a1)
    let w3 ← wire.Writer.bytes w2 s2
    ok (cont (iter1, w3))

/-- [gyre_helped::keygen::route_final]: loop 4:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_final_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (hands : alloc.vec.Vec keygen.HandOff) (j : Std.Usize) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => keygen.route_final_loop2_loop0.body hands j iter1 w1)
    (iter, w)

/-- [gyre_helped::keygen::route_final]: loop body 3:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_final_loop2.body
  (committee : keygen.Committee) (hands : alloc.vec.Vec keygen.HandOff)
  (head : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let w ← wire.Writer.new
    let s := alloc.vec.Vec.deref head
    let w1 ← wire.Writer.bytes w s
    let w2 ←
      keygen.route_final_loop2_loop0
        { start := 0#usize, «end» := committee.helpers } hands j w1
    let v ← wire.Writer.finish w2
    let out1 ← alloc.vec.Vec.push out (some v)
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::route_final]: loop 3:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_final_loop2
  (committee : keygen.Committee) (iter : core.ops.range.Range Std.Usize)
  (hands : alloc.vec.Vec keygen.HandOff) (head : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => keygen.route_final_loop2.body committee hands head
      iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::route_final]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.route_final
  (committee : keygen.Committee) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    wire.Abort)
  := do
  let n ← keygen.Committee.parties committee
  let r ← keygen.same_tag replies committee.helpers keygen.FINAL
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let macs :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.U8 32#usize))
        committee.helpers
    let hands := alloc.vec.Vec.with_capacity keygen.HandOff committee.helpers
    let (macs1, hands1, ok1) ←
      keygen.route_final_loop0 { start := 0#usize, «end» := committee.helpers }
        committee.holders committee.threshold committee.helpers
        committee.corrupt committee.lanes committee.level committee.shared
        replies macs hands true
    if ok1
    then
      let head ←
        if committee.shared
        then ok (alloc.vec.Vec.new Std.U8)
        else
          do
          let i ← 32#usize * committee.helpers
          let start ← 1#usize + i
          let v ← Slice.index_usize replies 0#usize
          let i1 ← start + 32#usize
          let i2 ← i1 + 4#usize
          let i3 ← 23#usize * key.N2
          let i4 ← core.num.Usize.div_ceil i3 8#usize
          let i5 ← i2 + i4
          let i6 ← i5 + 64#usize
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) v { start, «end» := i6 }
          alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let out := alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec Std.U8)) n
      let out1 ←
        keygen.route_final_loop1 committee
          { start := 0#usize, «end» := committee.helpers } macs1 out
      let i ← n - committee.helpers
      let out2 ←
        keygen.route_final_loop2 committee { start := 0#usize, «end» := i }
          hands1 head out1
      ok (core.result.Result.Ok out2)
    else ok (core.result.Result.Err wire.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
      wire.Abort) residual

/-- [gyre_helped::keygen::read_seal]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.read_seal
  (bytes : Slice Std.U8) (m : Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) wire.Abort)
  := do
  let r ← wire.Reader.new bytes
  let (r1, r2) ← wire.Reader.list r key.N2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val
    if b
    then
      let (r3, r4) ← keygen.read_macs r2 m
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r5 ← wire.Reader.end r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (val, val1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 32#usize)))
            (core.convert.FromSame wire.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 32#usize)))
          (core.convert.FromSame wire.Abort) residual
    else
      let i := alloc.vec.Vec.len val
      if i != 32#usize
      then
        let i1 := alloc.vec.Vec.len val
        if i1 != key.N2
        then ok (core.result.Result.Err wire.Abort.Malformed)
        else
          let (r3, r4) ← keygen.read_macs r2 m
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let r5 ← wire.Reader.end r4
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (val, val1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8
                32#usize))) (core.convert.FromSame wire.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8
              32#usize))) (core.convert.FromSame wire.Abort) residual
      else
        let (r3, r4) ← keygen.read_macs r2 m
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r5 ← wire.Reader.end r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (val, val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8
              32#usize))) (core.convert.FromSame wire.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 32#usize)))
            (core.convert.FromSame wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 32#usize)))
      (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::to_all]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.to_all_loop.body
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) messages i
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
    let out1 ← alloc.vec.Vec.push out (some v1)
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::to_all]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.to_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => keygen.to_all_loop.body messages iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::to_all]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.to_all
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len messages
  let out := alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec Std.U8)) i
  let i1 := alloc.vec.Vec.len messages
  keygen.to_all_loop { start := 0#usize, «end» := i1 } messages out

/-- [gyre_helped::keygen::to_helpers]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.to_helpers_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ => let out1 ← alloc.vec.Vec.push out none
              ok (cont (iter1, out1))

/-- [gyre_helped::keygen::to_helpers]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.to_helpers_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => keygen.to_helpers_loop.body iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::to_helpers]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.to_helpers
  (committee : keygen.Committee)
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  let out ← keygen.to_all messages
  let i ← keygen.Committee.parties committee
  keygen.to_helpers_loop { start := committee.helpers, «end» := i } out

/-- [gyre_helped::keygen::route_seals]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_seals_loop0.body
  (committee : keygen.Committee) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lists, macs, ok1))
  | some a =>
    let v ← Slice.index_usize replies a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 1#usize }
    let r ← keygen.read_seal s committee.helpers
    match r with
    | core.result.Result.Ok p =>
      let (list, row) := p
      let lists1 ← alloc.vec.Vec.push lists list
      let macs1 ← alloc.vec.Vec.push macs row
      ok (cont (iter1, lists1, macs1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, lists, macs, false))

/-- [gyre_helped::keygen::route_seals]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_seals_loop0
  (committee : keygen.Committee) (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 32#usize))) × Bool)
  := do
  loop
    (fun (iter1, lists1, macs1, ok2) => keygen.route_seals_loop0.body committee
      replies iter1 lists1 macs1 ok2)
    (iter, lists, macs, ok1)

/-- [gyre_helped::keygen::route_seals]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_seals_loop1.body
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some a =>
    if ok1
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) lists a
      let i := alloc.vec.Vec.len v
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) lists 0#usize
      let i1 := alloc.vec.Vec.len v1
      ok (cont (iter1, i = i1))
    else ok (cont (iter1, false))

/-- [gyre_helped::keygen::route_seals]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_seals_loop1
  (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.route_seals_loop1.body lists iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::keygen::route_seals]: loop body 3:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_seals_loop2_loop0.body
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some a =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) lists a
    let s := alloc.vec.Vec.deref v
    let w1 ← wire.Writer.values w s
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 32#usize))) macs a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 b
    let s1 ← lift (Array.to_slice a1)
    let w2 ← wire.Writer.bytes w1 s1
    ok (cont (iter1, w2))

/-- [gyre_helped::keygen::route_seals]: loop 3:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_seals_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (b : Std.Usize) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => keygen.route_seals_loop2_loop0.body lists macs b iter1
      w1)
    (iter, w)

/-- [gyre_helped::keygen::route_seals]: loop body 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_seals_loop2.body
  (committee : keygen.Committee)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let w ← wire.Writer.new
    let w1 ←
      keygen.route_seals_loop2_loop0
        { start := 0#usize, «end» := committee.helpers } lists macs b w
    let v ← wire.Writer.finish w1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::route_seals]: loop 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_seals_loop2
  (committee : keygen.Committee) (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.route_seals_loop2.body committee lists macs
      iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::route_seals]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.route_seals
  (committee : keygen.Committee) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    wire.Abort)
  := do
  let r ← keygen.same_tag replies committee.helpers keygen.SEAL
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let lists :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) committee.helpers
    let macs :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.U8 32#usize))
        committee.helpers
    let (lists1, macs1, ok1) ←
      keygen.route_seals_loop0 committee
        { start := 0#usize, «end» := committee.helpers } replies lists macs
        true
    if ok1
    then
      let ok2 ←
        keygen.route_seals_loop1
          { start := 0#usize, «end» := committee.helpers } lists1 true
      if ok2
      then
        let out :=
          alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) committee.helpers
        let out1 ←
          keygen.route_seals_loop2 committee
            { start := 0#usize, «end» := committee.helpers } lists1 macs1 out
        let v ← keygen.to_helpers committee out1
        ok (core.result.Result.Ok v)
      else ok (core.result.Result.Err wire.Abort.Malformed)
    else ok (core.result.Result.Err wire.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
      wire.Abort) residual

/-- [gyre_helped::keygen::read_list]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.read_list
  (bytes : Slice Std.U8) (limit : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) wire.Abort)
  := do
  let r ← wire.Reader.new bytes
  let (r1, r2) ← wire.Reader.list r limit
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::keygen::open_lists]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.open_lists_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) (len : Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer ×
    Std.Usize × Bool) (wire.Writer × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, ok1))
  | some a =>
    let v ← Slice.index_usize replies a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 1#usize }
    let i ← 2#usize * levels.BLIND
    let r ← keygen.read_list s i
    match r with
    | core.result.Result.Ok list =>
      let len1 ← if a = 0#usize
                 then ok (alloc.vec.Vec.len list)
                 else ok len
      let ok2 : Bool ←
        if ok1
        then let i1 := alloc.vec.Vec.len list
             ok (i1 = len1)
        else ok false
      let s1 := alloc.vec.Vec.deref list
      let w1 ← wire.Writer.values w s1
      ok (cont (iter1, w1, len1, ok2))
    | core.result.Result.Err _ => ok (cont (iter1, w, len, false))

/-- [gyre_helped::keygen::open_lists]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.open_lists_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (w : wire.Writer) (len : Std.Usize)
  (ok1 : Bool) :
  Result (wire.Writer × Bool)
  := do
  loop
    (fun (iter1, w1, len1, ok2) => keygen.open_lists_loop0.body replies iter1
      w1 len1 ok2)
    (iter, w, len, ok1)

/-- [gyre_helped::keygen::open_lists]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.open_lists_loop1.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 bytes
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::open_lists]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.open_lists_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.open_lists_loop1.body bytes iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::open_lists]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.open_lists
  (committee : keygen.Committee) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    wire.Abort)
  := do
  let r ← keygen.same_tag replies committee.helpers keygen.OPEN
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let w ← wire.Writer.new
    let w1 ← wire.Writer.number w committee.helpers
    let (w2, ok1) ←
      keygen.open_lists_loop0 { start := 0#usize, «end» := committee.helpers }
        replies w1 0#usize true
    if ok1
    then
      let bytes ← wire.Writer.finish w2
      let out :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) committee.helpers
      let out1 ←
        keygen.open_lists_loop1
          { start := 0#usize, «end» := committee.helpers } bytes out
      let v ← keygen.to_helpers committee out1
      ok (core.result.Result.Ok v)
    else ok (core.result.Result.Err wire.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
      wire.Abort) residual

/-- [gyre_helped::keygen::read_dealing]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.read_dealing_loop.body
  (committee : keygen.Committee) (i : Std.Usize) (i1 : Std.Usize)
  (m : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) 
  (b : Bool) (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : wire.Reader) (row : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool) ((Slice Std.U8) × Std.Usize
    × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, row, ok1))
  | some b1 =>
    let sent ←
      if b1 < committee.helpers
      then
        keygen.Committee.sent
          {
            holders := i,
            threshold := i1,
            helpers := m,
            corrupt := i2,
            lanes := i3,
            level := i4,
            shared := b
          } p b1
      else ok 0#usize
    let (r1, r2) ← wire.Reader.values r sent
    match r1 with
    | core.result.Result.Ok v =>
      let row1 ← alloc.vec.Vec.push row v
      ok (cont (iter1, r2, row1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, r2, row, false))

/-- [gyre_helped::keygen::read_dealing]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.read_dealing_loop
  (committee : keygen.Committee) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (m : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool) (p : Std.Usize)
  (r : wire.Reader) (row : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool)
  :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × Bool)
  := do
  loop
    (fun (iter1, r1, row1, ok2) => keygen.read_dealing_loop.body committee i i1
      m i2 i3 i4 b p iter1 r1 row1 ok2)
    (iter, r, row, ok1)

/-- [gyre_helped::keygen::read_dealing]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.read_dealing
  (committee : keygen.Committee) (bytes : Slice Std.U8) (p : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    wire.Abort)
  := do
  let n ← keygen.Committee.parties committee
  let r ← wire.Reader.new bytes
  let (r1, r2) ← wire.Reader.number r n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val != n
    then ok (core.result.Result.Err wire.Abort.Malformed)
    else
      let row := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) n
      let (s, i, row1, ok1) ←
        keygen.read_dealing_loop committee { start := 0#usize, «end» := n }
          committee.holders committee.threshold committee.helpers
          committee.corrupt committee.lanes committee.level committee.shared p
          r2 row true
      if ok1
      then
        let r3 ← wire.Reader.end { bytes := s, «at» := i }
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok row1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame
            wire.Abort) residual
      else ok (core.result.Result.Err wire.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame
      wire.Abort) residual

/-- [gyre_helped::keygen::route_deals]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_deals_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (m : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (ok1 : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) × Bool) ((alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, ok1))
  | some p =>
    let v ← Slice.index_usize replies p
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 1#usize }
    let r ←
      keygen.read_dealing
        {
          holders := i,
          threshold := i1,
          helpers := m,
          corrupt := i2,
          lanes := i3,
          level := i4,
          shared := b
        } s p
    match r with
    | core.result.Result.Ok row =>
      let parts1 ← alloc.vec.Vec.push parts row
      ok (cont (iter1, parts1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, parts, false))

/-- [gyre_helped::keygen::route_deals]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_deals_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (m : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) 
  (b : Bool) (replies : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (ok1 : Bool)
  :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) × Bool)
  := do
  loop
    (fun (iter1, parts1, ok2) => keygen.route_deals_loop0.body i i1 m i2 i3 i4
      b replies iter1 parts1 ok2)
    (iter, parts, ok1)

/-- [gyre_helped::keygen::route_deals]: loop body 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_deals_loop1_loop0.body
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some p =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U32))) parts p
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v b
    let s := alloc.vec.Vec.deref v1
    let w1 ← wire.Writer.values w s
    ok (cont (iter1, w1))

/-- [gyre_helped::keygen::route_deals]: loop 2:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_deals_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (b : Std.Usize) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => keygen.route_deals_loop1_loop0.body parts b iter1 w1)
    (iter, w)

/-- [gyre_helped::keygen::route_deals]: loop body 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.route_deals_loop1.body
  (n : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let w ← wire.Writer.new
    let w1 ←
      keygen.route_deals_loop1_loop0 { start := 0#usize, «end» := n } parts b w
    let v ← wire.Writer.finish w1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::route_deals]: loop 1:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.route_deals_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.route_deals_loop1.body n parts iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::route_deals]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.route_deals
  (committee : keygen.Committee) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    wire.Abort)
  := do
  let n ← keygen.Committee.parties committee
  let r ← keygen.same_tag replies n keygen.DEAL
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let parts :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (alloc.vec.Vec Std.U32)) n
    let (parts1, ok1) ←
      keygen.route_deals_loop0 { start := 0#usize, «end» := n }
        committee.holders committee.threshold committee.helpers
        committee.corrupt committee.lanes committee.level committee.shared
        replies parts true
    if ok1
    then
      let out :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) committee.helpers
      let out1 ←
        keygen.route_deals_loop1
          { start := 0#usize, «end» := committee.helpers } n parts1 out
      let v ← keygen.to_helpers committee out1
      ok (core.result.Result.Ok v)
    else ok (core.result.Result.Err wire.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
      wire.Abort) residual

/-- [gyre_helped::keygen::engine_relay]: loop body 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keygen.engine_relay_loop.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 bytes
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [gyre_helped::keygen::engine_relay]: loop 0:
    Source: 'gyre-helped/src/keygen.rs' -/
@[rust_loop]
def _root_.gyre_helped.keygen.engine_relay_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.engine_relay_loop.body bytes iter1 out1)
    (iter, out)

/-- [gyre_helped::keygen::engine_relay]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.engine_relay
  (committee : keygen.Committee) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    wire.Abort)
  := do
  let v ← Slice.index_usize replies 0#usize
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
      0#usize
  let r ← keygen.same_tag replies committee.helpers i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← keygen.Committee.geometry committee
    let r1 ← core.option.Option.ok_or o wire.Abort.Rule
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice (alloc.vec.Vec Std.U8))
          replies { «end» := committee.helpers }
      let r2 ← engine.relay val s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | engine.Relay.All bytes =>
          let out :=
            alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8)
              committee.helpers
          let out1 ←
            keygen.engine_relay_loop
              { start := 0#usize, «end» := committee.helpers } bytes out
          let v1 ← keygen.to_helpers committee out1
          ok (core.result.Result.Ok v1)
        | engine.Relay.Each out =>
          let v1 ← keygen.to_helpers committee out
          ok (core.result.Result.Ok v1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame wire.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
        wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
      wire.Abort) residual

/-- [gyre_helped::keygen::relay]:
    Source: 'gyre-helped/src/keygen.rs' -/
def _root_.gyre_helped.keygen.relay
  (committee : keygen.Committee) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    wire.Abort)
  := do
  let b ← keygen.Committee.valid committee
  if b
  then
    let i := Slice.len replies
    let i1 ← keygen.Committee.parties committee
    if i != i1
    then ok (core.result.Result.Err wire.Abort.Malformed)
    else
      let v ← Slice.index_usize replies 0#usize
      let b1 ← alloc.vec.Vec.is_empty Global v
      if b1
      then ok (core.result.Result.Err wire.Abort.Malformed)
      else
        let n := Slice.len replies
        let v1 ← Slice.index_usize replies 0#usize
        let tag ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
            0#usize
        if tag >= 1#u8
        then
          if tag <= 4#u8
          then keygen.engine_relay committee replies
          else
            match tag with
            | 16#uscalar =>
              let r ← keygen.same_tag replies n keygen.LINK_FIRST
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let r1 ← links.route_first replies 1#usize
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let v2 ← keygen.to_all val
                  ok (core.result.Result.Ok v2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                    (core.convert.FromSame wire.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                  (core.convert.FromSame wire.Abort) residual
            | 17#uscalar =>
              let r ← keygen.same_tag replies n keygen.LINK_SECOND
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let r1 ← links.route_second replies 1#usize
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let v2 ← keygen.to_all val
                  ok (core.result.Result.Ok v2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                    (core.convert.FromSame wire.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                  (core.convert.FromSame wire.Abort) residual
            | 18#uscalar => keygen.route_deals committee replies
            | 19#uscalar => keygen.open_lists committee replies
            | 20#uscalar => keygen.route_seals committee replies
            | 21#uscalar => keygen.route_final committee replies
            | _ => ok (core.result.Result.Err wire.Abort.Malformed)
        else
          match tag with
          | 16#uscalar =>
            let r ← keygen.same_tag replies n keygen.LINK_FIRST
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r1 ← links.route_first replies 1#usize
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let v2 ← keygen.to_all val
                ok (core.result.Result.Ok v2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                  (core.convert.FromSame wire.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                (core.convert.FromSame wire.Abort) residual
          | 17#uscalar =>
            let r ← keygen.same_tag replies n keygen.LINK_SECOND
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r1 ← links.route_second replies 1#usize
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let v2 ← keygen.to_all val
                ok (core.result.Result.Ok v2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                  (core.convert.FromSame wire.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
                (core.convert.FromSame wire.Abort) residual
          | 18#uscalar => keygen.route_deals committee replies
          | 19#uscalar => keygen.open_lists committee replies
          | 20#uscalar => keygen.route_seals committee replies
          | 21#uscalar => keygen.route_final committee replies
          | _ => ok (core.result.Result.Err wire.Abort.Malformed)
  else ok (core.result.Result.Err wire.Abort.Malformed)

end gyre_helped
