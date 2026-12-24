-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.CoreSrcOption
import Rust.SeedEnginePlan.Funs.CoreSrcTuple
import Rust.SeedEnginePlan.Funs.FirmPads
import Rust.SeedEnginePlan.Funs.FirmWords
import Rust.SeedEnginePlan.Funs.Program
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::tallies]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.tallies
  (self : program.Plan) : Result (Slice program.firm.Tallied) := do
  match self.firm with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default program.firm.Tallied
  | some firm1 => ok (alloc.vec.Vec.deref firm1.tallies)

/-- [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Last}::clone]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Last.Insts.CoreCloneClone.clone
  (self : program.firm.Last) : Result program.firm.Last := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.slot)
  let w ← program.Wire.Insts.CoreCloneClone.clone self.mask
  let p ← program.Place.Insts.CoreCloneClone.clone self.place
  let w1 ← program.Wire.Insts.CoreCloneClone.clone self.blind
  ok { slot := i, mask := w, place := p, blind := w1 }

/-- Trait implementation: [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Last}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Last.Insts.CoreCloneClone : core.clone.Clone program.firm.Last
  := {
  clone := program.firm.Last.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::StructuralPartialEq for seed_engine::program::firm::Last}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Last.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.firm.Last := {
}

/-- [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Last> for seed_engine::program::firm::Last}::eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Last.Insts.CoreCmpPartialEqLast.eq
  (self : program.firm.Last) (other : program.firm.Last) : Result Bool := do
  if self.slot = other.slot
  then
    let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.mask other.mask
    if b
    then
      let b1 ←
        program.Place.Insts.CoreCmpPartialEqPlace.eq self.place other.place
      if b1
      then program.Wire.Insts.CoreCmpPartialEqWire.eq self.blind other.blind
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Last> for seed_engine::program::firm::Last}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
impl_def program.firm.Last.Insts.CoreCmpPartialEqLast : core.cmp.PartialEq
  program.firm.Last program.firm.Last := {
  eq := program.firm.Last.Insts.CoreCmpPartialEqLast.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.firm.Last.Insts.CoreCmpPartialEqLast
}

/-- [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Last}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Last.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.firm.Last) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Last}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Last.Insts.CoreCmpEq : core.cmp.Eq program.firm.Last := {
  partialEqInst := program.firm.Last.Insts.CoreCmpPartialEqLast
  assert_fields_are_eq :=
    program.firm.Last.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Test}::clone]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Test.Insts.CoreCloneClone.clone
  (self : program.firm.Test) : Result program.firm.Test := do
  let r ← program.Ring.Insts.CoreCloneClone.clone self.ring
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.small
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.whole
  let i ← lift (core.clone.impls.CloneUsize.clone self.weighed)
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.blocks
  let b ← lift (core.clone.impls.CloneBool.clone self.split)
  let v3 ←
    alloc.vec.CloneVec.clone program.Place.Insts.CoreCloneClone self.levels
  let v4 ←
    alloc.vec.CloneVec.clone program.firm.Last.Insts.CoreCloneClone self.lasts
  let v5 ←
    alloc.vec.CloneVec.clone (core.option.Option.Insts.CoreCloneClone
      program.Wire.Insts.CoreCloneClone) self.rows
  let v6 ←
    alloc.vec.CloneVec.clone (core.option.Option.Insts.CoreCloneClone
      program.Wire.Insts.CoreCloneClone) self.gap
  ok
    {
      ring := r,
      small := v,
      whole := v1,
      weighed := i,
      blocks := v2,
      split := b,
      levels := v3,
      lasts := v4,
      rows := v5,
      gap := v6
    }

/-- Trait implementation: [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Test}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Test.Insts.CoreCloneClone : core.clone.Clone program.firm.Test
  := {
  clone := program.firm.Test.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::StructuralPartialEq for seed_engine::program::firm::Test}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Test.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.firm.Test := {
}

/-- [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Test> for seed_engine::program::firm::Test}::eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Test.Insts.CoreCmpPartialEqTest.eq
  (self : program.firm.Test) (other : program.firm.Test) : Result Bool := do
  if self.split = other.split
  then
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
    if b
    then
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize 
          self.small other.small
      if b1
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
            self.whole other.whole
        if b2
        then
          if self.weighed = other.weighed
          then
            let b3 ←
              alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
                self.blocks other.blocks
            if b3
            then
              let b4 ←
                alloc.vec.partial_eq.PartialEqVec.eq
                  program.Place.Insts.CoreCmpPartialEqPlace self.levels
                  other.levels
              if b4
              then
                let b5 ←
                  alloc.vec.partial_eq.PartialEqVec.eq
                    program.firm.Last.Insts.CoreCmpPartialEqLast self.lasts
                    other.lasts
                if b5
                then
                  let b6 ←
                    alloc.vec.partial_eq.PartialEqVec.eq
                      (core.option.Option.Insts.CoreCmpPartialEqOption
                      program.Wire.Insts.CoreCmpPartialEqWire) self.rows
                      other.rows
                  if b6
                  then
                    alloc.vec.partial_eq.PartialEqVec.eq
                      (core.option.Option.Insts.CoreCmpPartialEqOption
                      program.Wire.Insts.CoreCmpPartialEqWire) self.gap
                      other.gap
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Test> for seed_engine::program::firm::Test}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
impl_def program.firm.Test.Insts.CoreCmpPartialEqTest : core.cmp.PartialEq
  program.firm.Test program.firm.Test := {
  eq := program.firm.Test.Insts.CoreCmpPartialEqTest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.firm.Test.Insts.CoreCmpPartialEqTest
}

/-- [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Test}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Test.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.firm.Test) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Test}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Test.Insts.CoreCmpEq : core.cmp.Eq program.firm.Test := {
  partialEqInst := program.firm.Test.Insts.CoreCmpPartialEqTest
  assert_fields_are_eq :=
    program.firm.Test.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::StructuralPartialEq for seed_engine::program::firm::Tallied}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Tallied.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.firm.Tallied := {
}

/-- [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Tallied> for seed_engine::program::firm::Tallied}::eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Tallied.Insts.CoreCmpPartialEqTallied.eq
  (self : program.firm.Tallied) (other : program.firm.Tallied) :
  Result Bool
  := do
  if self.rule = other.rule
  then
    if self.name = other.name
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq
          program.firm.Test.Insts.CoreCmpPartialEqTest self.tests other.tests
      if b
      then
        if self.commit = other.commit
        then
          let b1 ←
            Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
              core.cmp.PartialEqUsize self.regions other.regions
          if b1
          then
            Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
              core.cmp.PartialEqUsize self.wires other.wires
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Tallied> for seed_engine::program::firm::Tallied}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
impl_def program.firm.Tallied.Insts.CoreCmpPartialEqTallied :
  core.cmp.PartialEq program.firm.Tallied program.firm.Tallied := {
  eq := program.firm.Tallied.Insts.CoreCmpPartialEqTallied.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.firm.Tallied.Insts.CoreCmpPartialEqTallied
}

/-- [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Tallied}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Tallied.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.firm.Tallied) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Tallied}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Tallied.Insts.CoreCmpEq : core.cmp.Eq program.firm.Tallied
  := {
  partialEqInst := program.firm.Tallied.Insts.CoreCmpPartialEqTallied
  assert_fields_are_eq :=
    program.firm.Tallied.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Tallied}::clone]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Tallied.Insts.CoreCloneClone.clone
  (self : program.firm.Tallied) : Result program.firm.Tallied := do
  let v ←
    alloc.vec.CloneVec.clone program.firm.Test.Insts.CoreCloneClone self.tests
  ok { self with tests := v }

/-- Trait implementation: [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Tallied}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Tallied.Insts.CoreCloneClone : core.clone.Clone
  program.firm.Tallied := {
  clone := program.firm.Tallied.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Summed}::clone]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Summed.Insts.CoreCloneClone.clone
  (self : program.firm.Summed) : Result program.firm.Summed := do
  ok self

/-- Trait implementation: [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Summed}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Summed.Insts.CoreCloneClone : core.clone.Clone
  program.firm.Summed := {
  clone := program.firm.Summed.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::Copy for seed_engine::program::firm::Summed}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Summed.Insts.CoreMarkerCopy : core.marker.Copy
  program.firm.Summed := {
  cloneInst := program.firm.Summed.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::StructuralPartialEq for seed_engine::program::firm::Summed}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Summed.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.firm.Summed := {
}

/-- [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Summed> for seed_engine::program::firm::Summed}::eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Summed.Insts.CoreCmpPartialEqSummed.eq
  (self : program.firm.Summed) (other : program.firm.Summed) :
  Result Bool
  := do
  let b ← program.Tie.Insts.CoreCmpPartialEqTie.eq self.tie other.tie
  if b
  then
    let b1 ←
      program.Place.Insts.CoreCmpPartialEqPlace.eq self.place other.place
    if b1
    then program.Wire.Insts.CoreCmpPartialEqWire.eq self.mu other.mu
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Summed> for seed_engine::program::firm::Summed}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
impl_def program.firm.Summed.Insts.CoreCmpPartialEqSummed : core.cmp.PartialEq
  program.firm.Summed program.firm.Summed := {
  eq := program.firm.Summed.Insts.CoreCmpPartialEqSummed.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.firm.Summed.Insts.CoreCmpPartialEqSummed
}

/-- [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Summed}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Summed.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.firm.Summed) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Summed}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Summed.Insts.CoreCmpEq : core.cmp.Eq program.firm.Summed := {
  partialEqInst := program.firm.Summed.Insts.CoreCmpPartialEqSummed
  assert_fields_are_eq :=
    program.firm.Summed.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::firm::{impl core::default::Default for seed_engine::program::firm::Firm}::default]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Firm.Insts.CoreDefaultDefault.default
  : Result program.firm.Firm := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default program.firm.Tallied
  let b ← core.default.DefaultBool.default
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default program.Place
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default program.Place
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default program.firm.Summed
  let v4 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize)
  let p ←
    Pair.Insts.CoreDefaultDefault.default core.default.DefaultUsize
      core.default.DefaultUsize
  ok
    {
      span := (core.default.DefaultUsize.default),
      tallies := v,
      audit := b,
      bare := v1,
      locks := v2,
      summed := v3,
      owners := v4,
      wide := (core.default.DefaultUsize.default),
      appended := p
    }

/-- Trait implementation: [seed_engine::program::firm::{impl core::default::Default for seed_engine::program::firm::Firm}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Firm.Insts.CoreDefaultDefault : core.default.Default
  program.firm.Firm := {
  default := program.firm.Firm.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::StructuralPartialEq for seed_engine::program::firm::Firm}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Firm.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.firm.Firm := {
}

/-- [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Firm> for seed_engine::program::firm::Firm}::eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Firm.Insts.CoreCmpPartialEqFirm.eq
  (self : program.firm.Firm) (other : program.firm.Firm) : Result Bool := do
  if self.audit = other.audit
  then
    if self.span = other.span
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq
          program.firm.Tallied.Insts.CoreCmpPartialEqTallied self.tallies
          other.tallies
      if b
      then
        let b1 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            program.Place.Insts.CoreCmpPartialEqPlace self.bare other.bare
        if b1
        then
          let b2 ←
            alloc.vec.partial_eq.PartialEqVec.eq
              program.Place.Insts.CoreCmpPartialEqPlace self.locks other.locks
          if b2
          then
            let b3 ←
              alloc.vec.partial_eq.PartialEqVec.eq
                program.firm.Summed.Insts.CoreCmpPartialEqSummed self.summed
                other.summed
            if b3
            then
              let b4 ←
                alloc.vec.partial_eq.PartialEqVec.eq
                  (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize
                  core.cmp.PartialEqUsize) self.owners other.owners
              if b4
              then
                if self.wide = other.wide
                then
                  Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
                    core.cmp.PartialEqUsize self.appended other.appended
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Firm> for seed_engine::program::firm::Firm}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
impl_def program.firm.Firm.Insts.CoreCmpPartialEqFirm : core.cmp.PartialEq
  program.firm.Firm program.firm.Firm := {
  eq := program.firm.Firm.Insts.CoreCmpPartialEqFirm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.firm.Firm.Insts.CoreCmpPartialEqFirm
}

/-- [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Firm}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Firm.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.firm.Firm) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Firm}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Firm.Insts.CoreCmpEq : core.cmp.Eq program.firm.Firm := {
  partialEqInst := program.firm.Firm.Insts.CoreCmpPartialEqFirm
  assert_fields_are_eq :=
    program.firm.Firm.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Firm}::clone]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Firm.Insts.CoreCloneClone.clone
  (self : program.firm.Firm) : Result program.firm.Firm := do
  let tallies ←
    alloc.vec.CloneVec.clone program.firm.Tallied.Insts.CoreCloneClone
      self.tallies
  let bare ←
    alloc.vec.CloneVec.clone program.Place.Insts.CoreCloneClone self.bare
  let locks ←
    alloc.vec.CloneVec.clone program.Place.Insts.CoreCloneClone self.locks
  let summed ←
    alloc.vec.CloneVec.clone program.firm.Summed.Insts.CoreCloneClone
      self.summed
  let owners ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × Std.Usize)) self.owners
  ok { self with tallies, bare, locks, summed, owners }

/-- Trait implementation: [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Firm}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Firm.Insts.CoreCloneClone : core.clone.Clone program.firm.Firm
  := {
  clone := program.firm.Firm.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Carry}::clone]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Carry.Insts.CoreCloneClone.clone
  (self : program.firm.Carry) : Result program.firm.Carry := do
  match self with
  | program.firm.Carry.Packed __self_0 =>
    let v ←
      alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × Std.Usize ×
        Std.Usize)) __self_0
    ok (program.firm.Carry.Packed v)
  | program.firm.Carry.Plain __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (program.firm.Carry.Plain i)
  | program.firm.Carry.Bare __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (program.firm.Carry.Bare i)
  | program.firm.Carry.List __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (program.firm.Carry.List i)

/-- Trait implementation: [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Carry}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Carry.Insts.CoreCloneClone : core.clone.Clone
  program.firm.Carry := {
  clone := program.firm.Carry.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::StructuralPartialEq for seed_engine::program::firm::Carry}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Carry.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.firm.Carry := {
}

/-- [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Carry> for seed_engine::program::firm::Carry}::eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Carry.Insts.CoreCmpPartialEqCarry.eq
  (self : program.firm.Carry) (other : program.firm.Carry) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.firm.Carry.Packed __self_0 =>
      match other with
      | program.firm.Carry.Packed __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq
          (TupleVUT.Insts.CoreCmpPartialEqTupleVUT core.cmp.PartialEqUsize
          core.cmp.PartialEqUsize core.cmp.PartialEqUsize) __self_0 __arg1_0
      | program.firm.Carry.Plain _ => fail panic
      | program.firm.Carry.Bare _ => fail panic
      | program.firm.Carry.List _ => fail panic
    | program.firm.Carry.Plain __self_0 =>
      match other with
      | program.firm.Carry.Packed _ => fail panic
      | program.firm.Carry.Plain __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.firm.Carry.Bare _ => fail panic
      | program.firm.Carry.List _ => fail panic
    | program.firm.Carry.Bare __self_0 =>
      match other with
      | program.firm.Carry.Packed _ => fail panic
      | program.firm.Carry.Plain _ => fail panic
      | program.firm.Carry.Bare __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.firm.Carry.List _ => fail panic
    | program.firm.Carry.List __self_0 =>
      match other with
      | program.firm.Carry.Packed _ => fail panic
      | program.firm.Carry.Plain _ => fail panic
      | program.firm.Carry.Bare _ => fail panic
      | program.firm.Carry.List __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Carry> for seed_engine::program::firm::Carry}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
impl_def program.firm.Carry.Insts.CoreCmpPartialEqCarry : core.cmp.PartialEq
  program.firm.Carry program.firm.Carry := {
  eq := program.firm.Carry.Insts.CoreCmpPartialEqCarry.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.firm.Carry.Insts.CoreCmpPartialEqCarry
}

/-- [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Carry}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Carry.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.firm.Carry) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Carry}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Carry.Insts.CoreCmpEq : core.cmp.Eq program.firm.Carry := {
  partialEqInst := program.firm.Carry.Insts.CoreCmpPartialEqCarry
  assert_fields_are_eq :=
    program.firm.Carry.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Load}::clone]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Load.Insts.CoreCloneClone.clone
  (self : program.firm.Load) : Result program.firm.Load := do
  let c ← program.firm.Carry.Insts.CoreCloneClone.clone self.carry
  let r ← program.Ring.Insts.CoreCloneClone.clone self.ring
  let i ← lift (core.clone.impls.CloneU32.clone self.senders)
  let a ← firm.words.Ask.Insts.CoreCloneClone.clone self.ask
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneUsize
      self.word
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.bytes)
  ok { carry := c, ring := r, senders := i, ask := a, word := o, bytes := i1 }

/-- Trait implementation: [seed_engine::program::firm::{impl core::clone::Clone for seed_engine::program::firm::Load}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Load.Insts.CoreCloneClone : core.clone.Clone program.firm.Load
  := {
  clone := program.firm.Load.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::firm::{impl core::marker::StructuralPartialEq for seed_engine::program::firm::Load}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Load.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.firm.Load := {
}

/-- [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Load> for seed_engine::program::firm::Load}::eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Load.Insts.CoreCmpPartialEqLoad.eq
  (self : program.firm.Load) (other : program.firm.Load) : Result Bool := do
  let b ←
    program.firm.Carry.Insts.CoreCmpPartialEqCarry.eq self.carry other.carry
  if b
  then
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
    if b1
    then
      if self.senders = other.senders
      then
        let b2 ← firm.words.Ask.Insts.CoreCmpPartialEqAsk.eq self.ask other.ask
        if b2
        then
          let b3 ←
            core.option.Option.Insts.CoreCmpPartialEqOption.eq
              core.cmp.PartialEqUsize self.word other.word
          if b3
          then ok (self.bytes = other.bytes)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::PartialEq<seed_engine::program::firm::Load> for seed_engine::program::firm::Load}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
impl_def program.firm.Load.Insts.CoreCmpPartialEqLoad : core.cmp.PartialEq
  program.firm.Load program.firm.Load := {
  eq := program.firm.Load.Insts.CoreCmpPartialEqLoad.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.firm.Load.Insts.CoreCmpPartialEqLoad
}

/-- [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Load}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Load.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.firm.Load) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::firm::{impl core::cmp::Eq for seed_engine::program::firm::Load}]
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Load.Insts.CoreCmpEq : core.cmp.Eq program.firm.Load := {
  partialEqInst := program.firm.Load.Insts.CoreCmpPartialEqLoad
  assert_fields_are_eq :=
    program.firm.Load.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::firm::class]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.class (ring : program.Ring) : Result firm.pads.Class := do
  match ring with
  | program.Ring.Bit => ok firm.pads.Class.Bits
  | program.Ring.Residue => ok firm.pads.Class.Long
  | program.Ring.K => ok firm.pads.Class.Bits
  | program.Ring.F => ok firm.pads.Class.Long
  | program.Ring.Z _ => ok firm.pads.Class.Wide
  | program.Ring.L _ => ok firm.pads.Class.Wide
  | program.Ring.P => ok firm.pads.Class.Bits
  | program.Ring.Six => ok firm.pads.Class.Bits
  | program.Ring.Short => ok firm.pads.Class.Short
  | program.Ring.P26 => ok firm.pads.Class.Short
  | program.Ring.Large => ok firm.pads.Class.Large
  | program.Ring.Large6 => ok firm.pads.Class.Large

/-- [seed_engine::program::firm::ask]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.ask
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize) :
  Result firm.words.Ask
  := do
  let s ← keys.Terms.small terms1
  let count1 ←
    match ring with
    | program.Ring.Bit => core.num.Usize.div_ceil count s.m
    | program.Ring.Residue => ok count
    | program.Ring.K => do
                        let i ← count * 256#usize
                        i / s.m
    | program.Ring.F => 11#usize * count
    | program.Ring.Z _ => core.num.Usize.div_ceil count s.m
    | program.Ring.L _ => do
                          let i ← count * 256#usize
                          i / s.m
    | program.Ring.P => ok count
    | program.Ring.Six => ok count
    | program.Ring.Short => ok count
    | program.Ring.P26 => 26#usize * count
    | program.Ring.Large => ok count
    | program.Ring.Large6 => ok count
  let c ← program.firm.class ring
  ok { «class» := c, count := count1, slots := (0#usize, 1#usize) }

/-- [seed_engine::program::firm::padded]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.padded
  (ring : program.Ring) (count : Std.Usize) (ask : firm.words.Ask)
  (bytes : Std.Usize) :
  Result Std.Usize
  := do
  match ring with
  | program.Ring.Bit =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.Residue =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.K =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.F =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.Z n => let i ← firm.pads.units n
                        i * count
  | program.Ring.L n =>
    let i ← firm.pads.units n
    let i1 ← i * 256#usize
    i1 * count
  | program.Ring.P =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.Six =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.Short =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.P26 =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.Large =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count
  | program.Ring.Large6 =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
        firm.pads.Class.Bits
    if b
    then ok bytes
    else ok ask.count

/-- [seed_engine::program::firm::within]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.within
  (ring : program.Ring) (bits : Std.Usize) : Result Bool := do
  match ring with
  | program.Ring.Bit => ok (¬ false)
  | program.Ring.Residue => ok (¬ false)
  | program.Ring.K => ok (¬ false)
  | program.Ring.F => ok (¬ false)
  | program.Ring.Z n => ok (n <= bits)
  | program.Ring.L n => ok (n = bits)
  | program.Ring.P => ok (¬ true)
  | program.Ring.Six => ok (¬ true)
  | program.Ring.Short => ok (¬ false)
  | program.Ring.P26 => ok (¬ false)
  | program.Ring.Large => ok (¬ true)
  | program.Ring.Large6 => ok (¬ true)

/-- [seed_engine::program::firm::opens_wide]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.opens_wide
  (step : program.Step) (run1 : Bool) (bits : Std.Usize) : Result Bool := do
  let b ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Open
  let b1 ← alloc.vec.Vec.is_empty Global step.parts
  let b2 := core.option.Option.is_some step.packed
  let b3 ←
    program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring (program.Ring.Z
      17#usize)
  let b4 : Bool ←
    match step.ring with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok false
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z _ => ok true
    | program.Ring.L _ => ok false
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok false
    | program.Ring.Large6 => ok false
  ok ((¬ b4) || ((b && b1) && ((¬ run1) || ((b2 && b3) && (bits = 17#usize)))))

/-- [seed_engine::program::firm::slots_of]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.slots_of_loop.body
  (nodes : Slice program.Node) (wires : Slice program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let w ← Slice.index_usize wires k1
    let n ← Slice.index_usize nodes w
    let i ← 1#u32 <<< n.slot
    let out1 ← lift (out ||| i)
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::slots_of]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.slots_of_loop
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice program.Node)
  (wires : Slice program.Wire) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.firm.slots_of_loop.body nodes wires iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::slots_of]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.slots_of
  (nodes : Slice program.Node) (wires : Slice program.Wire) :
  Result Std.U32
  := do
  let i := Slice.len wires
  program.firm.slots_of_loop { start := 0#usize, «end» := i } nodes wires 0#u32

/-- [seed_engine::program::firm::number_slots]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.number_slots_loop0_loop0.body
  (nodes : Slice program.Node) (numbers : Slice program.Numbers)
  (k1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let n ← Slice.index_usize numbers k1
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) n.bits b
    let n1 ← Slice.index_usize nodes w
    let i ← 1#u32 <<< n1.slot
    let out1 ← lift (out ||| i)
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::number_slots]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.number_slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice program.Node)
  (numbers : Slice program.Numbers) (out : Std.U32) (k1 : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.firm.number_slots_loop0_loop0.body nodes
      numbers k1 iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::number_slots]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.number_slots_loop0.body
  (nodes : Slice program.Node) (numbers : Slice program.Numbers)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let n ← Slice.index_usize numbers k1
    let i := alloc.vec.Vec.len n.bits
    let out1 ←
      program.firm.number_slots_loop0_loop0 { start := 0#usize, «end» := i }
        nodes numbers out k1
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::number_slots]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.number_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice program.Node)
  (numbers : Slice program.Numbers) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.firm.number_slots_loop0.body nodes numbers
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::number_slots]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.number_slots
  (nodes : Slice program.Node) (numbers : Slice program.Numbers) :
  Result Std.U32
  := do
  let i := Slice.len numbers
  program.firm.number_slots_loop0 { start := 0#usize, «end» := i } nodes
    numbers 0#u32

/-- [seed_engine::program::firm::kept_before]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.kept_before_loop.body
  (steps : Slice program.Step) (round : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let other ← Slice.index_usize steps i
    let b ←
      program.Kind.Insts.CoreCmpPartialEqKind.eq other.kind program.Kind.Kept
    let i1 ← other.round + 2#usize
    ok (cont (iter1, out || ((b && (other.round < round)) && (round <= i1))))

/-- [seed_engine::program::firm::kept_before]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.kept_before_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice program.Step)
  (round : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => program.firm.kept_before_loop.body steps round iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::kept_before]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.kept_before
  (steps : Slice program.Step) (round : Std.Usize) : Result Bool := do
  let i := Slice.len steps
  program.firm.kept_before_loop { start := 0#usize, «end» := i } steps round
    false

/-- [seed_engine::program::firm::linear_or_small]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.linear_or_small
  (step : program.Step) : Result (Bool × Bool) := do
  match step.form with
  | none => ok (false, false)
  | some form =>
    let plain ← alloc.vec.Vec.is_empty Global form.products
    let b ←
      program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Open
    let b1 := core.option.Option.is_none step.dot
    let b2 ← program.Ring.whole step.ring
    ok ((b && b1) && plain, (¬ plain) || b2)

/-- [seed_engine::program::firm::low_of_drawn]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.low_of_drawn
  (nodes : Slice program.Node) (op : program.Op) : Result Bool := do
  match op with
  | program.Op.Drawn _ _ => ok true
  | program.Op.Second _ _ => ok true
  | program.Op.Low a =>
    let n ← Slice.index_usize nodes a
    match n.op with
    | program.Op.Drawn _ _ => ok true
    | program.Op.Second _ _ => ok false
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
  | program.Op.Sum _ _ => ok true
  | program.Op.Given => ok true
  | program.Op.OfSet _ => ok true
  | program.Op.Shown => ok true
  | program.Op.Xor _ _ => ok true
  | program.Op.Not _ => ok true
  | program.Op.And _ _ => ok true
  | program.Op.Flip _ _ => ok true
  | program.Op.Concat _ => ok true
  | program.Op.Pick _ _ => ok true
  | program.Op.Zero => ok true

/-- [seed_engine::program::firm::searchable]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.searchable
  (nodes : Slice program.Node) (node : program.Node) (bits : Std.Usize) :
  Result Bool
  := do
  let drawn ← program.firm.low_of_drawn nodes node.op
  let whole ← program.Ring.whole node.ring
  let given : Bool ←
    match node.op with
    | program.Op.Drawn _ _ => ok false
    | program.Op.Second _ _ => ok false
    | program.Op.Low _ => ok false
    | program.Op.Sum _ _ => ok false
    | program.Op.Given => ok true
    | program.Op.OfSet _ => ok false
    | program.Op.Shown => ok false
    | program.Op.Xor _ _ => ok false
    | program.Op.Not _ => ok false
    | program.Op.And _ _ => ok false
    | program.Op.Flip _ _ => ok false
    | program.Op.Concat _ => ok false
    | program.Op.Pick _ _ => ok false
    | program.Op.Zero => ok false
  let wide : Bool ←
    match node.ring with
    | program.Ring.Bit => ok true
    | program.Ring.Residue => ok true
    | program.Ring.K => ok true
    | program.Ring.F => ok true
    | program.Ring.Z n =>
      ok ((bits = 22#usize) && ((n = 22#usize) || (¬ given)))
    | program.Ring.L _ => ok true
    | program.Ring.P => ok true
    | program.Ring.Six => ok true
    | program.Ring.Short => ok true
    | program.Ring.P26 => ok true
    | program.Ring.Large => ok true
    | program.Ring.Large6 => ok true
  ok ((((¬ given) || ((¬ whole) && (node.known = 0#u32))) && drawn) && wide)

/-- [seed_engine::program::firm::LOCK]
    Source: 'seed-engine/src/program/firm.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.program.firm.LOCK : Std.Usize := 512#usize

/-- [seed_engine::program::firm::same_tally]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.same_tally
  (a : program.firm.Tallied) (b : program.firm.Tallied) : Result Bool := do
  let b1 ←
    alloc.vec.partial_eq.PartialEqVec.eq
      program.firm.Test.Insts.CoreCmpPartialEqTest a.tests b.tests
  let b2 ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize a.regions b.regions
  let b3 ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize a.wires b.wires
  ok (((((a.name = b.name) && b1) && (a.commit = b.commit)) && b2) && b3)

/-- [seed_engine::program::firm::weighed_from]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.weighed_from_loop.body
  (tests : Slice program.firm.Test) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k1 =>
    let t ← Slice.index_usize tests k1
    ok (cont (iter1, good && (t.weighed >= done1)))

/-- [seed_engine::program::firm::weighed_from]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.weighed_from_loop
  (iter : core.ops.range.Range Std.Usize) (tests : Slice program.firm.Test)
  (done1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.weighed_from_loop.body tests done1
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::weighed_from]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.weighed_from
  (tests : Slice program.firm.Test) (done1 : Std.Usize) : Result Bool := do
  let i := Slice.len tests
  program.firm.weighed_from_loop { start := 0#usize, «end» := i } tests done1
    true

/-- [seed_engine::program::firm::extends_tallies]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.extends_tallies_loop0.body
  (new : Slice program.firm.Tallied) (old : Slice program.firm.Tallied)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let t ← Slice.index_usize new i
    let t1 ← Slice.index_usize old i
    let b ← program.firm.same_tally t t1
    ok (cont (iter1, good && b))

/-- [seed_engine::program::firm::extends_tallies]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.extends_tallies_loop0
  (iter : core.ops.range.Range Std.Usize) (new : Slice program.firm.Tallied)
  (old : Slice program.firm.Tallied) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.extends_tallies_loop0.body new old
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::extends_tallies]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.extends_tallies_loop1.body
  (new : Slice program.firm.Tallied) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let t ← Slice.index_usize new i
    let s := alloc.vec.Vec.deref t.tests
    let b ← program.firm.weighed_from s done1
    ok (cont (iter1, good && b))

/-- [seed_engine::program::firm::extends_tallies]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.extends_tallies_loop1
  (iter : core.ops.range.Range Std.Usize) (new : Slice program.firm.Tallied)
  (done1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.extends_tallies_loop1.body new done1
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::extends_tallies]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.extends_tallies
  (new : Slice program.firm.Tallied) (old : Slice program.firm.Tallied)
  (done1 : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len new
  let i1 := Slice.len old
  if i < i1
  then ok false
  else
    let i2 := Slice.len old
    let good ←
      program.firm.extends_tallies_loop0 { start := 0#usize, «end» := i2 } new
        old true
    let i3 := Slice.len old
    let i4 := Slice.len new
    program.firm.extends_tallies_loop1 { start := i3, «end» := i4 } new done1
      good

/-- [seed_engine::program::firm::extends_sizes]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.extends_sizes
  (new : program.firm.Firm) (was : program.firm.Firm) (done1 : Std.Usize) :
  Result Bool
  := do
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize new.appended was.appended
  let (_, i) := was.appended
  let (i1, _) := new.appended
  ok (((new.span = was.span) && ((new.wide = was.wide) || (was.wide =
    0#usize))) && (b || ((i = 0#usize) && (i1 > done1))))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::is_firm]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.is_firm (self : program.Plan) : Result Bool := do
  ok (core.option.Option.is_some self.firm)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::firm_bits]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.firm_bits (self : program.Plan) : Result Std.Usize := do
  match self.firm with
  | none => ok 0#usize
  | some firm1 => ok firm1.wide

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.owned_loop0.body
  (v : alloc.vec.Vec program.Numbers) (iter : core.ops.range.Range Std.Usize)
  (owners : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done owners)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v i
    match n.factors with
    | program.Factors.Direct tie _ =>
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Numbers) v i
      let i1 ← 1#u32 <<< n1.owner
      let (i2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          owners tie
      let i3 ← lift (i2 ||| i1)
      let owners1 := index_mut_back i3
      ok (cont (iter1, owners1))
    | program.Factors.Given _ => ok (cont (iter1, owners))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.owned_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (owners : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, owners1) => program.firm.Plan.owned_loop0.body v iter1
      owners1)
    (iter, owners)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.owned_loop1.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let b ← program.Kind.Insts.CoreCmpPartialEqKind.eq s.kind program.Kind.Sum
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let left1 ← left + i1
    ok (cont (iter1, left1))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.owned_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (left : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, left1) => program.firm.Plan.owned_loop1.body v iter1 left1)
    (iter, left)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop body 3:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.owned_loop2_loop0.body
  (sums : Slice program.firm.Summed) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k1 =>
    let s ← Slice.index_usize sums k1
    let s1 ← Slice.index_usize sums i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        program.Place.Insts.CoreCmpPartialEqPlace s.place s1.place
    ok (cont (iter1, good && b))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop 3:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.owned_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice program.firm.Summed)
  (good : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Plan.owned_loop2_loop0.body sums i
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop body 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.owned_loop2.body
  (v : alloc.vec.Vec program.Step) (sums : Slice program.firm.Summed)
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (owners : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U32)) (Bool × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, owners))
  | some i =>
    let s ← Slice.index_usize sums i
    let i1 := s.tie
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        owners i1
    let s1 ← Slice.index_usize sums i
    let i3 := s1.place
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i3
    let i4 ← lift (~~~ s2.senders)
    let i5 ← lift (i2 &&& i4)
    let good1 ←
      program.firm.Plan.owned_loop2_loop0 { start := 0#usize, «end» := i } sums
        (good && (i5 = 0#u32)) i
    let s3 ← Slice.index_usize sums i
    let i6 := s3.tie
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        owners i6
    let owners1 := index_mut_back 1#u32
    ok (cont (iter1, good1, owners1))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.owned_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (sums : Slice program.firm.Summed) (good : Bool)
  (owners : alloc.vec.Vec Std.U32) :
  Result (Bool × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, good1, owners1) => program.firm.Plan.owned_loop2.body v sums
      iter1 good1 owners1)
    (iter, good, owners)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop body 4:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.owned_loop3.body
  (owners : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        owners i
    let i2 ← core.num.U32.count_ones i1
    ok (cont (iter1, good && (i2 = 1#u32)))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]: loop 4:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.owned_loop3
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (owners : alloc.vec.Vec Std.U32) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Plan.owned_loop3.body owners iter1
      good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::owned]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.owned
  (self : program.Plan) (sums : Slice program.firm.Summed) : Result Bool := do
  let i := alloc.vec.Vec.len self.ties
  let owners ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := alloc.vec.Vec.len self.numbers
  let owners1 ←
    program.firm.Plan.owned_loop0 { start := 0#usize, «end» := i1 }
      self.numbers owners
  let i2 := alloc.vec.Vec.len self.steps
  let left ←
    program.firm.Plan.owned_loop1 { start := 0#usize, «end» := i2 } self.steps
      0#usize
  let i3 := Slice.len sums
  let (good, owners2) ←
    program.firm.Plan.owned_loop2 { start := 0#usize, «end» := i3 } self.steps
      sums true owners1
  let i4 := alloc.vec.Vec.len owners2
  let good1 ←
    program.firm.Plan.owned_loop3 { start := 0#usize, «end» := i4 } good
      owners2
  let i5 := Slice.len sums
  ok (good1 && (left = i5))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::sums]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.sums
  (self : program.Plan) : Result (Slice program.firm.Summed) := do
  match self.firm with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default program.firm.Summed
  | some firm1 => ok (alloc.vec.Vec.deref firm1.summed)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::searchable]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.searchable_loop0.body
  (v : alloc.vec.Vec program.Line) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v i
    let b := core.option.Option.is_none l.form.star
    ok (cont (iter1, good && b))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::searchable]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.searchable_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Line)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Plan.searchable_loop0.body v iter1
      good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::searchable]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.searchable_loop1.body
  (v : alloc.vec.Vec program.Node) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b ← program.firm.searchable s n bits
    ok (cont (iter1, good && b))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::searchable]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.searchable_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (good : Bool) (bits : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Plan.searchable_loop1.body v bits iter1
      good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::searchable]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.searchable (self : program.Plan) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.factors
  let s ← program.firm.Plan.sums self
  let b1 ← program.firm.Plan.owned self s
  let bits ← program.firm.Plan.firm_bits self
  let i := alloc.vec.Vec.len self.lines
  let good ←
    program.firm.Plan.searchable_loop0 { start := 0#usize, «end» := i }
      self.lines (b && b1)
  program.firm.Plan.searchable_loop1
    { start := 0#usize, «end» := self.own_wires } self.nodes good bits

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::commit_in]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.commit_in_loop.body
  (r : Std.Usize) (all : Slice program.firm.Tallied)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize all i
    if t.commit = r
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::commit_in]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.commit_in_loop
  (iter : core.ops.range.Range Std.Usize) (r : Std.Usize)
  (all : Slice program.firm.Tallied) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.commit_in_loop.body r all iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::commit_in]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.commit_in
  (self : program.Plan) (r : Std.Usize) : Result (Option Std.Usize) := do
  let all ← program.firm.Plan.tallies self
  let i := Slice.len all
  program.firm.Plan.commit_in_loop { start := 0#usize, «end» := i } r all none

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::after_reveal]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.after_reveal
  (self : program.Plan) (r : Std.Usize) : Result Bool := do
  if r > 2#usize
  then
    let i ← r - 2#usize
    let o ← program.firm.Plan.commit_in self i
    ok (core.option.Option.is_some o)
  else ok false

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::locks]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.locks
  (self : program.Plan) : Result (Slice program.Place) := do
  match self.firm with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default program.Place
  | some firm1 => ok (alloc.vec.Vec.deref firm1.locks)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::is_bare]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.is_bare
  (self : program.Plan) (step : Std.Usize) : Result Bool := do
  match self.firm with
  | none => ok false
  | some firm1 =>
    let s := alloc.vec.Vec.deref firm1.bare
    core.slice.Slice.contains program.Place.Insts.CoreCmpPartialEqPlace s step

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::is_audit]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.is_audit (self : program.Plan) : Result Bool := do
  match self.firm with
  | none => ok false
  | some firm1 => if firm1.audit
                  then ok true
                  else ok false

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reveal_in]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.reveal_in
  (self : program.Plan) (r : Std.Usize) : Result (Option Std.Usize) := do
  if r > 0#usize
  then let i ← r - 1#usize
       program.firm.Plan.commit_in self i
  else ok none

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::rings_of]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.rings_of_loop.body
  (tests : alloc.vec.Vec program.firm.Test)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Ring) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Ring)) (alloc.vec.Vec program.Ring))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Test) tests i
    let out1 ← alloc.vec.Vec.push out t.ring
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::rings_of]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.rings_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (tests : alloc.vec.Vec program.firm.Test) (out : alloc.vec.Vec program.Ring)
  :
  Result (alloc.vec.Vec program.Ring)
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.rings_of_loop.body tests iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::rings_of]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.rings_of
  (self : program.Plan) (check1 : Std.Usize) :
  Result (alloc.vec.Vec program.Ring)
  := do
  let s ← program.firm.Plan.tallies self
  let t ← Slice.index_usize s check1
  let out := alloc.vec.Vec.with_capacity program.Ring 3#usize
  let i := alloc.vec.Vec.len t.tests
  program.firm.Plan.rings_of_loop { start := 0#usize, «end» := i } t.tests out

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::last_reveal]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.last_reveal_loop.body
  (all : Slice program.firm.Tallied) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize all i
    let i1 ← t.commit + 1#usize
    let out1 ← program.larger out i1
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::last_reveal]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.last_reveal_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice program.firm.Tallied)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.last_reveal_loop.body all iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::last_reveal]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.last_reveal
  (self : program.Plan) : Result Std.Usize := do
  let all ← program.firm.Plan.tallies self
  let i := Slice.len all
  program.firm.Plan.last_reveal_loop { start := 0#usize, «end» := i } all
    0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::same_bare]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.same_bare_loop.body
  (self : program.Plan) (old : program.Plan)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let b ← program.firm.Plan.is_bare self i
    let b1 ← program.firm.Plan.is_bare old i
    ok (cont (iter1, good && (b = b1)))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::same_bare]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.same_bare_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (old : program.Plan) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Plan.same_bare_loop.body self old iter1
      good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::same_bare]:
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Plan.same_bare
  (self : program.Plan) (old : program.Plan) (count : Std.Usize) :
  Result Bool
  := do
  program.firm.Plan.same_bare_loop { start := 0#usize, «end» := count } self
    old true

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::extends_firm]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.extends_firm
  (self : program.Plan) (old : program.Plan) (done1 : Std.Usize) :
  Result Bool
  := do
  let b ← program.firm.Plan.is_firm self
  let b1 ← program.firm.Plan.is_firm old
  let b2 ← program.firm.Plan.is_audit self
  let b3 ← program.firm.Plan.is_audit old
  let good : Bool ←
    if (b = b1) && (b2 = b3)
    then
      do
      let s ← program.firm.Plan.tallies self
      let s1 ← program.firm.Plan.tallies old
      program.firm.extends_tallies s s1 done1
    else ok false
  let i := alloc.vec.Vec.len old.steps
  let b4 ← program.firm.Plan.same_bare self old i
  match self.firm with
  | none => ok (good && b4)
  | some new =>
    match old.firm with
    | none => ok (good && b4)
    | some was =>
      let b5 ← program.firm.extends_sizes new was done1
      ok ((good && b4) && b5)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundle_rings]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.bundle_rings_loop0.body
  (self : program.Plan) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (any : Bool) (widths : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.U64) (Bool
    × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (any, widths))
  | some i =>
    let i1 ← Slice.index_usize places i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.steps i1
    let b := core.option.Option.is_some step.packed
    let b1 := core.option.Option.is_some step.packed
    match step.ring with
    | program.Ring.Bit => ok (cont (iter1, any || b, widths))
    | program.Ring.Residue => ok (cont (iter1, any || b, widths))
    | program.Ring.K => ok (cont (iter1, any || b, widths))
    | program.Ring.F => ok (cont (iter1, any || b, widths))
    | program.Ring.Z n =>
      if b1
      then
        let i2 ← 1#u64 <<< n
        let widths1 ← lift (widths ||| i2)
        ok (cont (iter1, any || b, widths1))
      else ok (cont (iter1, any || b, widths))
    | program.Ring.L _ => ok (cont (iter1, any || b, widths))
    | program.Ring.P => ok (cont (iter1, any || b, widths))
    | program.Ring.Six => ok (cont (iter1, any || b, widths))
    | program.Ring.Short => ok (cont (iter1, any || b, widths))
    | program.Ring.P26 => ok (cont (iter1, any || b, widths))
    | program.Ring.Large => ok (cont (iter1, any || b, widths))
    | program.Ring.Large6 => ok (cont (iter1, any || b, widths))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundle_rings]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.bundle_rings_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (places : Slice Std.Usize) (any : Bool) (widths : Std.U64) :
  Result (Bool × Std.U64)
  := do
  loop
    (fun (iter1, any1, widths1) => program.firm.Plan.bundle_rings_loop0.body
      self places iter1 any1 widths1)
    (iter, any, widths)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundle_rings]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.bundle_rings_loop1.body
  (widths : Std.U64) (out : alloc.vec.Vec program.Ring) :
  Result (ControlFlow (Std.U64 × (alloc.vec.Vec program.Ring)) (alloc.vec.Vec
    program.Ring))
  := do
  if widths != 0#u64
  then
    let i ← core.num.U64.trailing_zeros widths
    let i1 ← lift (UScalar.cast .Usize i)
    let out1 ← alloc.vec.Vec.push out (program.Ring.Z i1)
    let i2 ← widths - 1#u64
    let widths1 ← lift (widths &&& i2)
    ok (cont (widths1, out1))
  else ok (done out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundle_rings]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.bundle_rings_loop1
  (widths : Std.U64) (out : alloc.vec.Vec program.Ring) :
  Result (alloc.vec.Vec program.Ring)
  := do
  loop
    (fun (widths1, out1) => program.firm.Plan.bundle_rings_loop1.body widths1
      out1)
    (widths, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundle_rings]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.bundle_rings
  (self : program.Plan) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec program.Ring)
  := do
  let i := Slice.len places
  let (any, widths) ←
    program.firm.Plan.bundle_rings_loop0 { start := 0#usize, «end» := i } self
      places false 0#u64
  let out ←
    if any
    then
      do
      let y ←
        lift (Std.Array.to_slice
          (Array.make 3#usize [
             program.Ring.Bit, program.Ring.Residue, program.Ring.Short
             ] : Array program.Ring 3#usize))
      ok (alloc.slice.Slice.into_vec y)
    else ok (alloc.vec.Vec.new program.Ring)
  program.firm.Plan.bundle_rings_loop1 widths out

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::packed_on]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.packed_on_loop.body
  (v : alloc.vec.Vec program.Step) (places : Slice Std.Usize)
  (ring : program.Ring) (first : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (steps : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (lanes1 : alloc.vec.Vec Std.Usize) (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize) ×
    Std.Usize) ((alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (steps, most))
  | some i =>
    let i1 ← Slice.index_usize places i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i1
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring ring
    match step.packed with
    | none => ok (cont (iter1, steps, lanes1, most))
    | some s =>
      if b
      then
        if first <= s
        then
          let i2 ← first + len
          if s < i2
          then
            let i3 ← Slice.index_usize places i
            let i4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) lanes1 s
            let steps1 ← alloc.vec.Vec.push steps (i3, s, i4)
            let (i5, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) lanes1 s
            let i6 ← i5 + step.count
            let lanes2 := index_mut_back i6
            let i7 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) lanes2 s
            let most1 ← program.larger most i7
            ok (cont (iter1, steps1, lanes2, most1))
          else ok (cont (iter1, steps, lanes1, most))
        else ok (cont (iter1, steps, lanes1, most))
      else ok (cont (iter1, steps, lanes1, most))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::packed_on]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.packed_on_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (places : Slice Std.Usize) (ring : program.Ring) (first : Std.Usize)
  (len : Std.Usize) (steps : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (lanes1 : alloc.vec.Vec Std.Usize) (most : Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, steps1, lanes2, most1) =>
      program.firm.Plan.packed_on_loop.body v places ring first len iter1
      steps1 lanes2 most1)
    (iter, steps, lanes1, most)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::packed_on]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.packed_on
  (self : program.Plan) (places : Slice Std.Usize) (ring : program.Ring)
  (p : (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize)
  := do
  let (first, len) := p
  let lanes1 ←
    alloc.vec.from_elem core.clone.CloneUsize 0#usize self.terms.slots
  let i := Slice.len places
  program.firm.Plan.packed_on_loop { start := 0#usize, «end» := i } self.steps
    places ring first len (alloc.vec.Vec.new (Std.Usize × Std.Usize ×
    Std.Usize)) lanes1 0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundle_of]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.bundle_of
  (self : program.Plan)
  (p : ((alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) × Std.Usize))
  (ring : program.Ring) (slots : (Std.Usize × Std.Usize)) (word : Std.Usize) :
  Result program.firm.Load
  := do
  let (steps, most) := p
  let a ← program.firm.ask self.terms ring most
  let points : Bool ←
    match ring with
    | program.Ring.Bit => ok true
    | program.Ring.Residue => ok false
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z _ => ok true
    | program.Ring.L _ => ok false
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok false
    | program.Ring.Large6 => ok false
  let most1 ←
    if points
    then do
         let s ← keys.Terms.small self.terms
         s.m * a.count
    else ok most
  let bytes ← program.Ring.bytes ring most1
  if self.run
  then
    ok
      {
        carry := (program.firm.Carry.Packed steps),
        ring,
        senders := self.parties.preparers,
        ask := { a with slots },
        word := (some word),
        bytes
      }
  else
    ok
      {
        carry := (program.firm.Carry.Packed steps),
        ring,
        senders := self.parties.preparers,
        ask := { a with slots },
        word := none,
        bytes
      }

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundles]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.bundles_loop.body
  (self : program.Plan) (places : Slice Std.Usize) (slots : Std.Usize)
  (span : Std.Usize) (rings : alloc.vec.Vec program.Ring)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec program.firm.Load) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.firm.Load)) (alloc.vec.Vec program.firm.Load))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i := alloc.vec.Vec.len rings
    let i1 ← k1 / i
    let first ← span * i1
    let i2 := alloc.vec.Vec.len rings
    let i3 ← k1 % i2
    let ring ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Ring)
        rings i3
    let i4 ← slots - first
    let len ← if i4 < span
              then slots - first
              else ok span
    let (v, i5) ← program.firm.Plan.packed_on self places ring (first, len)
    if i5 > 0#usize
    then
      let i6 := alloc.vec.Vec.len out
      let l ← program.firm.Plan.bundle_of self (v, i5) ring (first, len) i6
      let out1 ← alloc.vec.Vec.push out l
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundles]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.bundles_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (places : Slice Std.Usize) (slots : Std.Usize) (span : Std.Usize)
  (rings : alloc.vec.Vec program.Ring) (out : alloc.vec.Vec program.firm.Load)
  :
  Result (alloc.vec.Vec program.firm.Load)
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.bundles_loop.body self places slots
      span rings iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::bundles]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.bundles
  (self : program.Plan) (places : Slice Std.Usize) (slots : Std.Usize)
  (span : Std.Usize) :
  Result (alloc.vec.Vec program.firm.Load)
  := do
  let rings ← program.firm.Plan.bundle_rings self places
  let b ← alloc.vec.Vec.is_empty Global rings
  let i ←
    if b
    then ok 0#usize
    else
      do
      let i1 := alloc.vec.Vec.len rings
      let i2 ← core.num.Usize.div_ceil slots span
      i1 * i2
  program.firm.Plan.bundles_loop { start := 0#usize, «end» := i } self places
    slots span rings (alloc.vec.Vec.new program.firm.Load)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::single]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.single
  (self : program.Plan) (place : Std.Usize) (words : Std.Usize) :
  Result program.firm.Load
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.steps place
  let bytes ← program.Step.size step
  let ask ← program.firm.ask self.terms step.ring step.count
  let list : Bool ←
    match step.kind with
    | program.Kind.Input _ => ok true
    | program.Kind.Note _ => ok true
    | program.Kind.Kept => ok false
    | program.Kind.Open => ok false
    | program.Kind.Loose _ => ok false
    | program.Kind.Sum => ok false
    | program.Kind.Cut _ => ok false
  if list
  then
    ok
      {
        carry := (program.firm.Carry.List place),
        ring := step.ring,
        senders := step.senders,
        ask,
        word := none,
        bytes
      }
  else
    let b ← program.firm.Plan.is_bare self place
    if b
    then
      ok
        {
          carry := (program.firm.Carry.Bare place),
          ring := step.ring,
          senders := step.senders,
          ask,
          word := none,
          bytes
        }
    else
      if self.run
      then
        let b1 ←
          program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Bit
        if b1
        then
          let s ← keys.Terms.small self.terms
          let bytes1 ← wire.bytes ask.count s.m
          ok
            {
              carry := (program.firm.Carry.Plain place),
              ring := step.ring,
              senders := step.senders,
              ask,
              word := (some words),
              bytes := bytes1
            }
        else
          ok
            {
              carry := (program.firm.Carry.Plain place),
              ring := step.ring,
              senders := step.senders,
              ask,
              word := (some words),
              bytes
            }
      else
        let i ← program.firm.padded step.ring step.count ask bytes
        ok
          {
            carry := (program.firm.Carry.Plain place),
            ring := step.ring,
            senders := step.senders,
            ask := { ask with count := i },
            word := none,
            bytes
          }

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::singles]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.singles_loop.body
  (self : program.Plan) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec program.firm.Load) (words : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.firm.Load) × Std.Usize) (alloc.vec.Vec program.firm.Load))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize places i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.steps i1
    let b := core.option.Option.is_none s.packed
    if b
    then
      let i2 ← Slice.index_usize places i
      let load ← program.firm.Plan.single self i2 words
      let b1 := core.option.Option.is_some load.word
      let i3 ← lift (UScalar.cast_fromBool .Usize b1)
      let words1 ← words + i3
      let out1 ← alloc.vec.Vec.push out load
      ok (cont (iter1, out1, words1))
    else ok (cont (iter1, out, words))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::singles]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.singles_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (places : Slice Std.Usize) (out : alloc.vec.Vec program.firm.Load)
  (words : Std.Usize) :
  Result (alloc.vec.Vec program.firm.Load)
  := do
  loop
    (fun (iter1, out1, words1) => program.firm.Plan.singles_loop.body self
      places iter1 out1 words1)
    (iter, out, words)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::singles]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.singles
  (self : program.Plan) (places : Slice Std.Usize)
  (out : alloc.vec.Vec program.firm.Load) :
  Result (alloc.vec.Vec program.firm.Load)
  := do
  let words := alloc.vec.Vec.len out
  let i := Slice.len places
  program.firm.Plan.singles_loop { start := 0#usize, «end» := i } self places
    out words

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::loads]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.loads
  (self : program.Plan) (r : Std.Usize) :
  Result (alloc.vec.Vec program.firm.Load)
  := do
  let span ←
    match self.firm with
    | none => ok 1#usize
    | some firm1 => ok firm1.span
  let i ← r - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.rounds i
  let s := alloc.vec.Vec.deref v
  let out ← program.firm.Plan.bundles self s self.terms.slots span
  let i1 ← r - 1#usize
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.rounds i1
  let s1 := alloc.vec.Vec.deref v1
  program.firm.Plan.singles self s1 out

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::worded]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.worded_loop.body
  (loads : alloc.vec.Vec program.firm.Load)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec firm.words.Ask)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.words.Ask)) (alloc.vec.Vec firm.words.Ask))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) loads i
    let b := core.option.Option.is_some l.word
    if b
    then
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.firm.Load) loads i
      let out1 ← alloc.vec.Vec.push out l1.ask
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::worded]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.worded_loop
  (iter : core.ops.range.Range Std.Usize)
  (loads : alloc.vec.Vec program.firm.Load)
  (out : alloc.vec.Vec firm.words.Ask) :
  Result (alloc.vec.Vec firm.words.Ask)
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.worded_loop.body loads iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::worded]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.worded
  (self : program.Plan) (r : Std.Usize) :
  Result (alloc.vec.Vec firm.words.Ask)
  := do
  let loads ←
    if r > 0#usize
    then
      if self.run
      then program.firm.Plan.loads self r
      else ok (alloc.vec.Vec.new program.firm.Load)
    else ok (alloc.vec.Vec.new program.firm.Load)
  let i := alloc.vec.Vec.len loads
  program.firm.Plan.worded_loop { start := 0#usize, «end» := i } loads
    (alloc.vec.Vec.new firm.words.Ask)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::committed]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.committed
  (self : program.Plan) (r : Std.Usize) :
  Result (alloc.vec.Vec program.Ring)
  := do
  let o ← program.firm.Plan.commit_in self r
  match o with
  | none =>
    if r = 0#usize
    then
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ program.Ring.K ] : Array
          program.Ring 1#usize))
      ok (alloc.slice.Slice.into_vec y)
    else ok (alloc.vec.Vec.new program.Ring)
  | some check1 => program.firm.Plan.rings_of self check1

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::tallies_once]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.tallies_once (self : program.Plan) : Result Bool := do
  let s ← program.firm.Plan.tallies self
  let i := Slice.len s
  if i = 1#usize
  then
    let s1 ← program.firm.Plan.tallies self
    let t ← Slice.index_usize s1 0#usize
    let i1 := alloc.vec.Vec.len t.tests
    ok (i1 <= 3#usize)
  else ok false

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::asks]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.asks_loop.body
  (self : program.Plan) (rings : alloc.vec.Vec program.Ring)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec firm.words.Ask)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.words.Ask)) (alloc.vec.Vec firm.words.Ask))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Ring)
        rings i
    let a ← program.firm.ask self.terms r 1#usize
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::asks]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.asks_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (out : alloc.vec.Vec firm.words.Ask) (rings : alloc.vec.Vec program.Ring) :
  Result (alloc.vec.Vec firm.words.Ask)
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.asks_loop.body self rings iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::asks]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.asks
  (self : program.Plan) (r : Std.Usize) :
  Result ((alloc.vec.Vec firm.words.Ask) × Std.Usize)
  := do
  let out ← program.firm.Plan.worded self r
  let rings ← program.firm.Plan.committed self r
  let first := alloc.vec.Vec.len out
  let i := alloc.vec.Vec.len rings
  let out1 ←
    program.firm.Plan.asks_loop { start := 0#usize, «end» := i } self out rings
  ok (out1, first)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::pad_at]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.pad_at_loop.body
  (loads : Slice program.firm.Load) («at» : Std.Usize) (pair : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize loads i
    let b : Bool ←
      match l.carry with
      | program.firm.Carry.Packed _ => ok false
      | program.firm.Carry.Plain _ => ok true
      | program.firm.Carry.Bare _ => ok false
      | program.firm.Carry.List _ => ok false
    let shared : Bool ←
      if b
      then
        do
        let l1 ← Slice.index_usize loads i
        let i1 ← lift (l1.senders &&& pair)
        ok (i1 = pair)
      else ok false
    if shared
    then
      let l1 ← Slice.index_usize loads i
      let l2 ← Slice.index_usize loads «at»
      let b1 ←
        firm.pads.Class.Insts.CoreCmpPartialEqClass.eq l1.ask.class
          l2.ask.class
      if b1
      then
        let l3 ← Slice.index_usize loads i
        let out1 ← out + l3.ask.count
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::pad_at]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.pad_at_loop
  (iter : core.ops.range.Range Std.Usize) (loads : Slice program.firm.Load)
  («at» : Std.Usize) (pair : Std.U32) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.pad_at_loop.body loads «at» pair
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::pad_at]:
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Plan.pad_at
  (self : program.Plan) (loads : Slice program.firm.Load) («at» : Std.Usize)
  (pair : Std.U32) :
  Result Std.Usize
  := do
  program.firm.Plan.pad_at_loop { start := 0#usize, «end» := «at» } loads «at»
    pair 0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::cover_at]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.cover_at_loop.body
  (self : program.Plan) (loads : Slice program.firm.Load)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize loads i
    let l1 ← Slice.index_usize loads i
    match l.carry with
    | program.firm.Carry.Packed _ =>
      match l1.ring with
      | program.Ring.Bit => ok (cont (iter1, out))
      | program.Ring.Residue => ok (cont (iter1, out))
      | program.Ring.K => ok (cont (iter1, out))
      | program.Ring.F => ok (cont (iter1, out))
      | program.Ring.Z n =>
        let i1 ← firm.pads.units n
        let s ← keys.Terms.small self.terms
        let i2 ← i1 * s.m
        let l2 ← Slice.index_usize loads i
        let i3 ← i2 * l2.ask.count
        let out1 ← out + i3
        ok (cont (iter1, out1))
      | program.Ring.L _ => ok (cont (iter1, out))
      | program.Ring.P => ok (cont (iter1, out))
      | program.Ring.Six => ok (cont (iter1, out))
      | program.Ring.Short => ok (cont (iter1, out))
      | program.Ring.P26 => ok (cont (iter1, out))
      | program.Ring.Large => ok (cont (iter1, out))
      | program.Ring.Large6 => ok (cont (iter1, out))
    | program.firm.Carry.Plain _ => ok (cont (iter1, out))
    | program.firm.Carry.Bare _ => ok (cont (iter1, out))
    | program.firm.Carry.List _ => ok (cont (iter1, out))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::cover_at]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.cover_at_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (loads : Slice program.firm.Load) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.cover_at_loop.body self loads iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::cover_at]:
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Plan.cover_at
  (self : program.Plan) (loads : Slice program.firm.Load) («at» : Std.Usize) :
  Result Std.Usize
  := do
  program.firm.Plan.cover_at_loop { start := 0#usize, «end» := «at» } self
    loads 0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reach]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.reach_loop0_loop0.body
  (m : Std.Usize) (loads : alloc.vec.Vec program.firm.Load)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize)
  (plain : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize) × (Array Std.Usize 4#usize)) ((Array Std.Usize 4#usize) × (Array
    Std.Usize 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, plain))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) loads i
    let i1 := read_discriminant l.ask.class
    let «class» ← lift (IScalar.hcast .Usize i1)
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) loads i
    let l2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) loads i
    match l2.carry with
    | program.firm.Carry.Packed _ =>
      if «class» < 3#usize
      then
        let i2 ← Array.index_usize out «class»
        let i3 ←
          Array.index_usize (Array.make 3#usize [ m, 1#usize, 1#usize ])
            «class»
        let i4 ← l1.ask.count * i3
        let i5 ← program.larger i2 i4
        let a ← Array.update out «class» i5
        ok (cont (iter1, a, plain))
      else ok (cont (iter1, out, plain))
    | program.firm.Carry.Plain _ =>
      if «class» < 4#usize
      then
        let i2 ←
          Array.index_usize
            (Array.make 4#usize [ 8#usize, 1#usize, 1#usize, 1#usize ]) «class»
        let i3 ← l1.ask.count * i2
        let i4 ← Array.index_usize plain «class»
        let i5 ← i4 + i3
        let a ← Array.update plain «class» i5
        ok (cont (iter1, out, a))
      else ok (cont (iter1, out, plain))
    | program.firm.Carry.Bare _ => ok (cont (iter1, out, plain))
    | program.firm.Carry.List _ => ok (cont (iter1, out, plain))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reach]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.reach_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize)
  (m : Std.Usize) (loads : alloc.vec.Vec program.firm.Load)
  (plain : Array Std.Usize 4#usize) :
  Result ((Array Std.Usize 4#usize) × (Array Std.Usize 4#usize))
  := do
  loop
    (fun (iter1, out1, plain1) => program.firm.Plan.reach_loop0_loop0.body m
      loads iter1 out1 plain1)
    (iter, out, plain)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reach]: loop body 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.reach_loop0_loop1.body
  (plain : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize out c
    let i1 ← Array.index_usize plain c
    let i2 ← program.larger i i1
    let a ← Array.update out c i2
    ok (cont (iter1, a))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reach]: loop 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.reach_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize)
  (plain : Array Std.Usize 4#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.reach_loop0_loop1.body plain iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reach]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.reach_loop0.body
  (self : program.Plan) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let loads ← program.firm.Plan.loads self r
    let plain := Array.repeat 4#usize 0#usize
    let i := alloc.vec.Vec.len loads
    let (out1, plain1) ←
      program.firm.Plan.reach_loop0_loop0 { start := 0#usize, «end» := i } out
        m loads plain
    let i1 ← Array.index_usize out1 3#usize
    let s := alloc.vec.Vec.deref loads
    let i2 := alloc.vec.Vec.len loads
    let i3 ← program.firm.Plan.cover_at self s i2
    let i4 ← program.larger i1 i3
    let a ← Array.update out1 3#usize i4
    let out2 ←
      program.firm.Plan.reach_loop0_loop1
        { start := 0#usize, «end» := 4#usize } a plain1
    ok (cont (iter1, out2))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reach]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.reach_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (out : Array Std.Usize 4#usize) (m : Std.Usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.reach_loop0.body self m iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::reach]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.reach
  (self : program.Plan) : Result (Array Std.Usize 4#usize) := do
  let out := Array.repeat 4#usize 0#usize
  let t ← program.Plan.impl.terms self
  let s ← keys.Terms.small t
  let i ← program.Plan.impl.rounds self
  let i1 ← i + 1#usize
  program.firm.Plan.reach_loop0 { start := 1#usize, «end» := i1 } self out s.m

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::folded_bits]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.folded_bits
  (self : program.Plan) : Result Std.Usize := do
  if self.parties.folds
  then program.firm.Plan.firm_bits self
  else ok 0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::appended]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.appended
  (self : program.Plan) (r : Std.Usize) : Result Std.Usize := do
  match self.firm with
  | none => ok 0#usize
  | some firm1 =>
    let (i, i1) := firm1.appended
    if i = r
    then ok i1
    else ok 0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::load_at]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Plan.load_at_loop.body
  (loads : Slice program.firm.Load) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize loads i
    let i1 ← l.senders >>> j
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← lift (UScalar.cast .Usize i2)
    let l1 ← Slice.index_usize loads i
    let i4 ← i3 * l1.bytes
    let out1 ← out + i4
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::load_at]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Plan.load_at_loop
  (iter : core.ops.range.Range Std.Usize) (loads : Slice program.firm.Load)
  (j : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.firm.Plan.load_at_loop.body loads j iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::load_at]:
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Plan.load_at
  (self : program.Plan) (loads : Slice program.firm.Load) («at» : Std.Usize)
  (j : Std.Usize) :
  Result Std.Usize
  := do
  program.firm.Plan.load_at_loop { start := 0#usize, «end» := «at» } loads j
    0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::tails]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.tails
  (self : program.Plan) (r : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  let o ← program.firm.Plan.reveal_in self r
  match o with
  | none =>
    let o1 ← program.firm.Plan.commit_in self r
    let b := core.option.Option.is_some o1
    if b
    then ok (64#usize, 64#usize)
    else ok (0#usize, 0#usize)
  | some check1 =>
    let v ← program.firm.Plan.rings_of self check1
    let s := alloc.vec.Vec.deref v
    let i ← program.Ring.elements s
    let entry ← i + 32#usize
    let i1 ← core.num.U32.count_ones self.parties.preparers
    let i2 ← lift (UScalar.cast .Usize i1)
    let others ← i2 - 1#usize
    let b ← program.firm.Plan.is_audit self
    if b
    then ok (entry, 0#usize)
    else let i3 ← others * entry
         ok (entry, i3)

/-- [seed_engine::program::firm::{seed_engine::program::Plan}::sent_firm]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Plan.sent_firm
  (self : program.Plan) (r : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let loads ← program.firm.Plan.loads self r
  let s := alloc.vec.Vec.deref loads
  let i := alloc.vec.Vec.len loads
  let i1 ← program.firm.Plan.load_at self s i j
  let (i2, _) ← program.firm.Plan.tails self r
  i1 + i2

end seed_engine
