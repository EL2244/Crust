-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- Trait implementation: [ogive::seen::{impl core::marker::StructuralPartialEq for ogive::seen::Seen}]
    Source: 'ogive/src/seen.rs' -/
@[reducible]
def _root_.ogive.seen.Seen.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq seen.Seen := {
}

/-- [ogive::seen::{impl core::cmp::PartialEq<ogive::seen::Seen> for ogive::seen::Seen}::eq]:
    Source: 'ogive/src/seen.rs' -/
def _root_.ogive.seen.Seen.Insts.CoreCmpPartialEqSeen.eq
  (self : seen.Seen) (other : seen.Seen) : Result Bool := do
  if self.attempts = other.attempts
  then
    if self.kits = other.kits
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.gid
          other.gid
      if b
      then
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            self.pid other.pid
        if b1
        then
          if self.set = other.set
          then
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU16
              self.places other.places
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [ogive::seen::{impl core::cmp::PartialEq<ogive::seen::Seen> for ogive::seen::Seen}]
    Source: 'ogive/src/seen.rs' -/
@[reducible]
impl_def seen.Seen.Insts.CoreCmpPartialEqSeen : core.cmp.PartialEq seen.Seen
  seen.Seen := {
  eq := seen.Seen.Insts.CoreCmpPartialEqSeen.eq
  ne := core.cmp.PartialEq.ne.trait_default
    seen.Seen.Insts.CoreCmpPartialEqSeen
}

/-- [ogive::seen::{impl core::cmp::Eq for ogive::seen::Seen}::assert_fields_are_eq]:
    Source: 'ogive/src/seen.rs' -/
def _root_.ogive.seen.Seen.Insts.CoreCmpEq.assert_fields_are_eq
  (self : seen.Seen) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::seen::{impl core::cmp::Eq for ogive::seen::Seen}]
    Source: 'ogive/src/seen.rs' -/
@[reducible]
def _root_.ogive.seen.Seen.Insts.CoreCmpEq : core.cmp.Eq seen.Seen := {
  partialEqInst := seen.Seen.Insts.CoreCmpPartialEqSeen
  assert_fields_are_eq := seen.Seen.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ogive::seen::{ogive::seen::Seen}::name]:
    Source: 'ogive/src/seen.rs' -/
def _root_.ogive.seen.Seen.name (self : seen.Seen) : Result (Array Std.U8 16#usize) := do
  let out := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.pid
      { «end» := 16#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

end ogive
