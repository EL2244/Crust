-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRelay.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Shown> for seed_engine::program::Shown}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Shown.Insts.CoreCmpPartialEqShown.eq
  (self : program.Shown) (other : program.Shown) : Result Bool := do
  if self.given = other.given
  then
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
    if b
    then
      if self.count = other.count
      then ok (self.ready = other.ready)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Shown> for seed_engine::program::Shown}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Shown.Insts.CoreCmpPartialEqShown : core.cmp.PartialEq
  program.Shown program.Shown := {
  eq := program.Shown.Insts.CoreCmpPartialEqShown.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Form> for seed_engine::program::Form}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Form.Insts.CoreCmpPartialEqForm.eq
  (self : program.Form) (other : program.Form) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
      program.Wire.Insts.CoreCmpPartialEqWire
      program.Wire.Insts.CoreCmpPartialEqWire) self.products other.products
  if b
  then
    let b1 ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        program.Wire.Insts.CoreCmpPartialEqWire self.linear other.linear
    if b1
    then
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (Pair.Insts.CoreCmpPartialEqPair
        program.Wire.Insts.CoreCmpPartialEqWire
        program.Wire.Insts.CoreCmpPartialEqWire) self.star other.star
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Form> for seed_engine::program::Form}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq program.Form
  program.Form := {
  eq := program.Form.Insts.CoreCmpPartialEqForm.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::View> for seed_engine::program::View}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.View.Insts.CoreCmpPartialEqView.eq
  (self : program.View) (other : program.View) : Result Bool := do
  let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.wire other.wire
  if b
  then
    if self.start = other.start
    then if self.row = other.row
         then ok (self.step = other.step)
         else ok false
    else ok false
  else ok false

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Dot> for seed_engine::program::Dot}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Dot.Insts.CoreCmpPartialEqDot.eq
  (self : program.Dot) (other : program.Dot) : Result Bool := do
  let b ← program.View.Insts.CoreCmpPartialEqView.eq self.left other.left
  if b
  then
    let b1 ← program.View.Insts.CoreCmpPartialEqView.eq self.right other.right
    if b1
    then
      if self.outer = other.outer
      then
        if self.rows = other.rows
        then
          if self.cols = other.cols
          then ok (self.inner = other.inner)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Dot> for seed_engine::program::Dot}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Dot.Insts.CoreCmpPartialEqDot : core.cmp.PartialEq program.Dot
  program.Dot := {
  eq := program.Dot.Insts.CoreCmpPartialEqDot.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Public> for seed_engine::program::Public}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Public.Insts.CoreCmpPartialEqPublic.eq
  (self : program.Public) (other : program.Public) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Public> for seed_engine::program::Public}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Public.Insts.CoreCmpPartialEqPublic : core.cmp.PartialEq
  program.Public program.Public := {
  eq := program.Public.Insts.CoreCmpPartialEqPublic.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Step> for seed_engine::program::Step}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Step.Insts.CoreCmpPartialEqStep.eq
  (self : program.Step) (other : program.Step) : Result Bool := do
  if self.read = other.read
  then
    if self.round = other.round
    then
      let b ← program.Kind.Insts.CoreCmpPartialEqKind.eq self.kind other.kind
      if b
      then
        let b1 ←
          program.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
        if b1
        then
          if self.count = other.count
          then
            if self.senders = other.senders
            then
              let b2 ←
                core.option.Option.Insts.CoreCmpPartialEqOption.eq
                  program.Form.Insts.CoreCmpPartialEqForm self.form other.form
              if b2
              then
                let b3 ←
                  core.option.Option.Insts.CoreCmpPartialEqOption.eq
                    program.Wire.Insts.CoreCmpPartialEqWire self.mask
                    other.mask
                if b3
                then
                  let b4 ←
                    core.option.Option.Insts.CoreCmpPartialEqOption.eq
                      program.Wire.Insts.CoreCmpPartialEqWire self.out
                      other.out
                  if b4
                  then
                    let b5 ←
                      core.option.Option.Insts.CoreCmpPartialEqOption.eq
                        program.Public.Insts.CoreCmpPartialEqPublic self.public
                        other.public
                    if b5
                    then
                      let b6 ←
                        core.option.Option.Insts.CoreCmpPartialEqOption.eq
                          program.Public.Insts.CoreCmpPartialEqPublic
                          self.voids other.voids
                      if b6
                      then
                        let b7 ←
                          core.option.Option.Insts.CoreCmpPartialEqOption.eq
                            core.cmp.PartialEqUsize self.packed other.packed
                        if b7
                        then
                          if self.slot = other.slot
                          then
                            let b8 ←
                              core.option.Option.Insts.CoreCmpPartialEqOption.eq
                                program.Dot.Insts.CoreCmpPartialEqDot 
                                self.dot other.dot
                            if b8
                            then
                              let b9 ←
                                core.option.Option.Insts.CoreCmpPartialEqOption.eq
                                  program.Dot.Insts.CoreCmpPartialEqDot
                                  self.inner other.inner
                              if b9
                              then
                                let b10 ←
                                  alloc.vec.partial_eq.PartialEqVec.eq
                                    program.Wire.Insts.CoreCmpPartialEqWire
                                    self.parts other.parts
                                if b10
                                then
                                  let b11 ←
                                    alloc.vec.partial_eq.PartialEqVec.eq
                                      (Pair.Insts.CoreCmpPartialEqPair
                                      program.Wire.Insts.CoreCmpPartialEqWire
                                      program.Wire.Insts.CoreCmpPartialEqWire)
                                      self.also other.also
                                  if b11
                                  then
                                    if self.unseen = other.unseen
                                    then ok (self.part = other.part)
                                    else ok false
                                  else ok false
                                else ok false
                              else ok false
                            else ok false
                          else ok false
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Step> for seed_engine::program::Step}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq program.Step
  program.Step := {
  eq := program.Step.Insts.CoreCmpPartialEqStep.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Picks> for seed_engine::program::Picks}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Picks.Insts.CoreCmpPartialEqPicks.eq
  (self : program.Picks) (other : program.Picks) : Result Bool := do
  program.Public.Insts.CoreCmpPartialEqPublic.eq self other

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Picks> for seed_engine::program::Picks}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Picks.Insts.CoreCmpPartialEqPicks : core.cmp.PartialEq
  program.Picks program.Picks := {
  eq := program.Picks.Insts.CoreCmpPartialEqPicks.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Op> for seed_engine::program::Op}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Op.Insts.CoreCmpPartialEqOp.eq
  (self : program.Op) (other : program.Op) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Op.Drawn __self_0 __self_1 =>
      match other with
      | program.Op.Drawn __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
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
    | program.Op.Second __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | program.Op.Low _ => ok true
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
    | program.Op.Low __self_0 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low __arg1_0 =>
        program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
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
    | program.Op.Sum __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum __arg1_0 __arg1_1 =>
        let b ← core.cmp.impls.PartialEqBool.eq __self_1 __arg1_1
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq
            program.Wire.Insts.CoreCmpPartialEqWire __self_0 __arg1_0
        else ok false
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
    | program.Op.Given => ok true
    | program.Op.OfSet __self_0 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Given => ok true
      | program.Op.OfSet __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
      | program.Op.Shown => ok true
      | program.Op.Xor _ _ => ok true
      | program.Op.Not _ => ok true
      | program.Op.And _ _ => ok true
      | program.Op.Flip _ _ => ok true
      | program.Op.Concat _ => ok true
      | program.Op.Pick _ _ => ok true
      | program.Op.Zero => ok true
    | program.Op.Shown => ok true
    | program.Op.Xor __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok true
      | program.Op.Shown => ok true
      | program.Op.Xor __arg1_0 __arg1_1 =>
        let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
        if b
        then program.Wire.Insts.CoreCmpPartialEqWire.eq __self_1 __arg1_1
        else ok false
      | program.Op.Not _ => ok true
      | program.Op.And _ _ => ok true
      | program.Op.Flip _ _ => ok true
      | program.Op.Concat _ => ok true
      | program.Op.Pick _ _ => ok true
      | program.Op.Zero => ok true
    | program.Op.Not __self_0 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok true
      | program.Op.Shown => ok true
      | program.Op.Xor _ _ => ok true
      | program.Op.Not __arg1_0 =>
        program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
      | program.Op.And _ _ => ok true
      | program.Op.Flip _ _ => ok true
      | program.Op.Concat _ => ok true
      | program.Op.Pick _ _ => ok true
      | program.Op.Zero => ok true
    | program.Op.And __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok true
      | program.Op.Shown => ok true
      | program.Op.Xor _ _ => ok true
      | program.Op.Not _ => ok true
      | program.Op.And __arg1_0 __arg1_1 =>
        let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
        if b
        then program.Public.Insts.CoreCmpPartialEqPublic.eq __self_1 __arg1_1
        else ok false
      | program.Op.Flip _ _ => ok true
      | program.Op.Concat _ => ok true
      | program.Op.Pick _ _ => ok true
      | program.Op.Zero => ok true
    | program.Op.Flip __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok true
      | program.Op.Shown => ok true
      | program.Op.Xor _ _ => ok true
      | program.Op.Not _ => ok true
      | program.Op.And _ _ => ok true
      | program.Op.Flip __arg1_0 __arg1_1 =>
        let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
        if b
        then program.Public.Insts.CoreCmpPartialEqPublic.eq __self_1 __arg1_1
        else ok false
      | program.Op.Concat _ => ok true
      | program.Op.Pick _ _ => ok true
      | program.Op.Zero => ok true
    | program.Op.Concat __self_0 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok true
      | program.Op.Shown => ok true
      | program.Op.Xor _ _ => ok true
      | program.Op.Not _ => ok true
      | program.Op.And _ _ => ok true
      | program.Op.Flip _ _ => ok true
      | program.Op.Concat __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq
          (TupleVUT.Insts.CoreCmpPartialEqTupleVUT
          program.Wire.Insts.CoreCmpPartialEqWire core.cmp.PartialEqUsize
          core.cmp.PartialEqUsize) __self_0 __arg1_0
      | program.Op.Pick _ _ => ok true
      | program.Op.Zero => ok true
    | program.Op.Pick __self_0 __self_1 =>
      match other with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok true
      | program.Op.Low _ => ok true
      | program.Op.Sum _ _ => ok true
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok true
      | program.Op.Shown => ok true
      | program.Op.Xor _ _ => ok true
      | program.Op.Not _ => ok true
      | program.Op.And _ _ => ok true
      | program.Op.Flip _ _ => ok true
      | program.Op.Concat _ => ok true
      | program.Op.Pick __arg1_0 __arg1_1 =>
        let b ←
          alloc.vec.partial_eq.PartialEqVec.eq
            program.Wire.Insts.CoreCmpPartialEqWire __self_0 __arg1_0
        if b
        then program.Picks.Insts.CoreCmpPartialEqPicks.eq __self_1 __arg1_1
        else ok false
      | program.Op.Zero => ok true
    | program.Op.Zero => ok true
  else ok false

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Node> for seed_engine::program::Node}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Node.Insts.CoreCmpPartialEqNode.eq
  (self : program.Node) (other : program.Node) : Result Bool := do
  if self.output = other.output
  then
    if self.sealed = other.sealed
    then
      let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq self.ring other.ring
      if b
      then
        if self.count = other.count
        then
          if self.ready = other.ready
          then
            if self.known = other.known
            then
              if self.slot = other.slot
              then program.Op.Insts.CoreCmpPartialEqOp.eq self.op other.op
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Node> for seed_engine::program::Node}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Node.Insts.CoreCmpPartialEqNode : core.cmp.PartialEq program.Node
  program.Node := {
  eq := program.Node.Insts.CoreCmpPartialEqNode.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Family> for seed_engine::program::Family}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Family.Insts.CoreCmpPartialEqFamily.eq
  (self : program.Family) (other : program.Family) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Family.All => ok true
    | program.Family.Known __self_0 __self_1 =>
      match other with
      | program.Family.All => ok true
      | program.Family.Known __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqU32.eq __self_1 __arg1_1)
        else ok false
      | program.Family.One _ => ok true
    | program.Family.One __self_0 =>
      match other with
      | program.Family.All => ok true
      | program.Family.Known _ _ => ok true
      | program.Family.One __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
  else ok false

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Region> for seed_engine::program::Region}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Region.Insts.CoreCmpPartialEqRegion.eq
  (self : program.Region) (other : program.Region) : Result Bool := do
  if self.also = other.also
  then
    if self.apart = other.apart
    then
      let b ← program.Use.Insts.CoreCmpPartialEqUse.eq self.stream other.stream
      if b
      then
        let b1 ←
          program.Family.Insts.CoreCmpPartialEqFamily.eq self.family
            other.family
        if b1
        then
          let b2 ←
            program.Unit.Insts.CoreCmpPartialEqUnit.eq self.unit other.unit
          if b2
          then
            if self.slot = other.slot
            then
              let b3 ←
                Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
                  core.cmp.PartialEqUsize self.name other.name
              if b3
              then
                let b4 ←
                  core.option.Option.Insts.CoreCmpPartialEqOption.eq
                    core.cmp.PartialEqUsize self.copy other.copy
                if b4
                then
                  if self.len = other.len
                  then ok (self.start = other.start)
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Region> for seed_engine::program::Region}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Region.Insts.CoreCmpPartialEqRegion : core.cmp.PartialEq
  program.Region program.Region := {
  eq := program.Region.Insts.CoreCmpPartialEqRegion.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Alone> for seed_engine::program::Alone}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Alone.Insts.CoreCmpPartialEqAlone.eq
  (self : program.Alone) (other : program.Alone) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.small
      other.small
  if b
  then
    let b1 ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.whole
        other.whole
    if b1
    then
      let b2 ← program.Wire.Insts.CoreCmpPartialEqWire.eq self.mask other.mask
      if b2
      then
        let b3 ←
          program.Place.Insts.CoreCmpPartialEqPlace.eq self.opens other.opens
        if b3
        then
          let b4 ←
            program.Wire.Insts.CoreCmpPartialEqWire.eq self.blinds other.blinds
          if b4
          then
            program.Wire.Insts.CoreCmpPartialEqWire.eq self.common other.common
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Alone> for seed_engine::program::Alone}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Alone.Insts.CoreCmpPartialEqAlone : core.cmp.PartialEq
  program.Alone program.Alone := {
  eq := program.Alone.Insts.CoreCmpPartialEqAlone.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Folds> for seed_engine::program::Folds}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Folds.Insts.CoreCmpPartialEqFolds.eq
  (self : program.Folds) (other : program.Folds) : Result Bool := do
  if self.split = other.split
  then
    if self.alone = other.alone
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
                    core.option.Option.Insts.CoreCmpPartialEqOption.eq
                      (Pair.Insts.CoreCmpPartialEqPair
                      program.Wire.Insts.CoreCmpPartialEqWire
                      program.Place.Insts.CoreCmpPartialEqPlace) self.last
                      other.last
                  if b5
                  then
                    if self.tested = other.tested
                    then
                      let b6 ←
                        program.Wire.Insts.CoreCmpPartialEqWire.eq self.blinds
                          other.blinds
                      if b6
                      then
                        let b7 ←
                          alloc.vec.partial_eq.PartialEqVec.eq
                            program.Wire.Insts.CoreCmpPartialEqWire
                            self.further other.further
                        if b7
                        then
                          alloc.vec.partial_eq.PartialEqVec.eq
                            program.Alone.Insts.CoreCmpPartialEqAlone
                            self.by_slot other.by_slot
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Folds> for seed_engine::program::Folds}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Folds.Insts.CoreCmpPartialEqFolds : core.cmp.PartialEq
  program.Folds program.Folds := {
  eq := program.Folds.Insts.CoreCmpPartialEqFolds.eq
}

/-- [seed_engine::program::runs::same_check]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.same_check
  (a : program.runs.Checked) (b : program.runs.Checked) : Result Bool := do
  let b1 ←
    alloc.vec.partial_eq.PartialEqVec.eq
      program.Folds.Insts.CoreCmpPartialEqFolds a.folds b.folds
  let b2 ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize a.regions b.regions
  let b3 ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize a.wires b.wires
  ok (((((a.name = b.name) && b1) && (a.verdict = b.verdict)) && b2) && b3)

/-- [seed_engine::program::runs::same_checks]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.same_checks_loop.body
  (new : Slice program.runs.Checked) (old : Slice program.runs.Checked)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let c ← Slice.index_usize new i
    let c1 ← Slice.index_usize old i
    let b ← program.runs.same_check c c1
    ok (cont (iter1, good && b))

/-- [seed_engine::program::runs::same_checks]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.same_checks_loop
  (iter : core.ops.range.Range Std.Usize) (new : Slice program.runs.Checked)
  (old : Slice program.runs.Checked) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.same_checks_loop.body new old iter1
      good1)
    (iter, good)

/-- [seed_engine::program::runs::same_checks]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.same_checks
  (new : Slice program.runs.Checked) (old : Slice program.runs.Checked) :
  Result Bool
  := do
  let i := Slice.len old
  program.runs.same_checks_loop { start := 0#usize, «end» := i } new old true

/-- [seed_engine::program::runs::same_line]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.same_line
  (a : program.Line) (b : program.Line) : Result Bool := do
  let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq a.ring b.ring
  let b2 ← program.Form.Insts.CoreCmpPartialEqForm.eq a.form b.form
  let b3 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      program.Wire.Insts.CoreCmpPartialEqWire a.wire b.wire
  let b4 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      program.Public.Insts.CoreCmpPartialEqPublic a.public b.public
  let b5 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      a.slot b.slot
  let b6 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      program.Dot.Insts.CoreCmpPartialEqDot a.dot b.dot
  let b7 ←
    alloc.vec.partial_eq.PartialEqVec.eq
      program.Wire.Insts.CoreCmpPartialEqWire a.parts b.parts
  ok ((((((((b1 && (a.count = b.count)) && b2) && b3) && b4) && b5) && b6) &&
    b7) && (a.name = b.name))

/-- [seed_engine::program::runs::same_lines]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.same_lines_loop.body
  (new : Slice program.Line) (old : Slice program.Line)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let l ← Slice.index_usize new i
    let l1 ← Slice.index_usize old i
    let b ← program.runs.same_line l l1
    ok (cont (iter1, good && b))

/-- [seed_engine::program::runs::same_lines]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.same_lines_loop
  (iter : core.ops.range.Range Std.Usize) (new : Slice program.Line)
  (old : Slice program.Line) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.same_lines_loop.body new old iter1
      good1)
    (iter, good)

/-- [seed_engine::program::runs::same_lines]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.same_lines
  (new : Slice program.Line) (old : Slice program.Line) : Result Bool := do
  let i := Slice.len old
  program.runs.same_lines_loop { start := 0#usize, «end» := i } new old true

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::begins_with]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Plan.begins_with
  (self : program.Plan) (old : program.Plan) : Result Bool := do
  let i := alloc.vec.Vec.len old.nodes
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      program.Node) self.nodes { «end» := i }
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      program.Node) old.nodes ()
  let good ←
    core.slice.cmp.PartialEqSlice.eq program.Node.Insts.CoreCmpPartialEqNode s
      s1
  let i1 := alloc.vec.Vec.len old.steps
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      program.Step) self.steps { «end» := i1 }
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      program.Step) old.steps ()
  let b ←
    core.slice.cmp.PartialEqSlice.eq program.Step.Insts.CoreCmpPartialEqStep s2
      s3
  let i2 := alloc.vec.Vec.len old.publics
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      program.Shown) self.publics { «end» := i2 }
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      program.Shown) old.publics ()
  let b1 ←
    core.slice.cmp.PartialEqSlice.eq program.Shown.Insts.CoreCmpPartialEqShown
      s4 s5
  let i3 := alloc.vec.Vec.len old.regions
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      program.Region) self.regions { «end» := i3 }
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      program.Region) old.regions ()
  let b2 ←
    core.slice.cmp.PartialEqSlice.eq
      program.Region.Insts.CoreCmpPartialEqRegion s6 s7
  let s8 := alloc.vec.Vec.deref self.lines
  let s9 := alloc.vec.Vec.deref old.lines
  let b3 ← program.runs.same_lines s8 s9
  let s10 := alloc.vec.Vec.deref self.checks
  let s11 := alloc.vec.Vec.deref old.checks
  let b4 ← program.runs.same_checks s10 s11
  ok (((((good && b) && b1) && b2) && b3) && b4)

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Parties> for seed_engine::program::Parties}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Parties.Insts.CoreCmpPartialEqParties.eq
  (self : program.Parties) (other : program.Parties) : Result Bool := do
  if self.folds = other.folds
  then
    if self.preparers = other.preparers
    then
      if self.outsiders = other.outsiders
      then
        if self.wide = other.wide
        then ok (self.narrow = other.narrow)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::covers]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Plan.covers
  (self : program.Plan) (old : program.Plan) : Result Bool := do
  let b ← keys.Terms.Insts.CoreCmpPartialEqTerms.eq self.terms old.terms
  let b1 ←
    program.Parties.Insts.CoreCmpPartialEqParties.eq self.parties old.parties
  let i := alloc.vec.Vec.len self.nodes
  let i1 := alloc.vec.Vec.len old.nodes
  let i2 := alloc.vec.Vec.len self.publics
  let i3 := alloc.vec.Vec.len old.publics
  let i4 := alloc.vec.Vec.len self.steps
  let i5 := alloc.vec.Vec.len old.steps
  let i6 := alloc.vec.Vec.len self.checks
  let i7 := alloc.vec.Vec.len old.checks
  let i8 := alloc.vec.Vec.len self.regions
  let i9 := alloc.vec.Vec.len old.regions
  let i10 := alloc.vec.Vec.len self.rounds
  let i11 := alloc.vec.Vec.len old.rounds
  let i12 := alloc.vec.Vec.len self.lines
  let i13 := alloc.vec.Vec.len old.lines
  ok (((((((self.run && old.run) && b) && b1) && ((i >= i1) && (i2 >= i3))) &&
    ((i4 >= i5) && (i6 >= i7))) && ((i8 >= i9) && (i10 >= i11))) && (i12 >=
    i13))

/-- [seed_engine::program::runs::weighed_from]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.weighed_from_loop.body
  (folds : Slice program.Folds) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k1 =>
    let f ← Slice.index_usize folds k1
    ok (cont (iter1, good && (f.weighed >= done1)))

/-- [seed_engine::program::runs::weighed_from]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.weighed_from_loop
  (iter : core.ops.range.Range Std.Usize) (folds : Slice program.Folds)
  (done1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.weighed_from_loop.body folds done1
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::runs::weighed_from]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.weighed_from
  (folds : Slice program.Folds) (done1 : Std.Usize) : Result Bool := do
  let i := Slice.len folds
  program.runs.weighed_from_loop { start := 0#usize, «end» := i } folds done1
    true

/-- [seed_engine::program::runs::in_time]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.in_time
  (node : program.Node) (done1 : Std.Usize) : Result Bool := do
  if node.ready >= done1
  then ok true
  else
    let b : Bool ←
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
    ok (¬ b)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Plan.extends_loop0.body
  (v : alloc.vec.Vec program.Step) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    ok (cont (iter1, good && (s.round > done1)))

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Plan.extends_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (done1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.Plan.extends_loop0.body v done1 iter1
      good1)
    (iter, good)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop body 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Plan.extends_loop1.body
  (v : alloc.vec.Vec program.Node) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b ← program.runs.in_time n done1
    ok (cont (iter1, good && b))

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Plan.extends_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (done1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.Plan.extends_loop1.body v done1 iter1
      good1)
    (iter, good)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop body 2:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Plan.extends_loop2.body
  (v : alloc.vec.Vec program.Shown) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
        v i
    ok (cont (iter1, good && (s.ready >= done1)))

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop 2:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Plan.extends_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Shown)
  (done1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.Plan.extends_loop2.body v done1 iter1
      good1)
    (iter, good)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop body 3:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Plan.extends_loop3.body
  (v : alloc.vec.Vec program.runs.Checked) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.runs.Checked) v i
    let s := alloc.vec.Vec.deref c.folds
    let b ← program.runs.weighed_from s done1
    ok (cont (iter1, good && b))

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]: loop 3:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Plan.extends_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.runs.Checked) (done1 : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.Plan.extends_loop3.body v done1 iter1
      good1)
    (iter, good)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::extends]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Plan.extends
  (self : program.Plan) (old : program.Plan) (done1 : Std.Usize) :
  Result Bool
  := do
  let b ← program.runs.Plan.covers self old
  if b
  then
    let b1 ← program.runs.Plan.begins_with self old
    if b1
    then
      let b2 ← program.firm.Plan.extends_firm self old done1
      if b2
      then
        let b3 ← program.sealed.Plan.extends_seals self old
        if b3
        then
          let i := alloc.vec.Vec.len old.steps
          let i1 := alloc.vec.Vec.len self.steps
          let good ←
            program.runs.Plan.extends_loop0 { start := i, «end» := i1 }
              self.steps done1 true
          let i2 := alloc.vec.Vec.len old.nodes
          let i3 := alloc.vec.Vec.len self.nodes
          let good1 ←
            program.runs.Plan.extends_loop1 { start := i2, «end» := i3 }
              self.nodes done1 good
          let i4 := alloc.vec.Vec.len old.publics
          let i5 := alloc.vec.Vec.len self.publics
          let good2 ←
            program.runs.Plan.extends_loop2 { start := i4, «end» := i5 }
              self.publics done1 good1
          let i6 := alloc.vec.Vec.len old.checks
          let i7 := alloc.vec.Vec.len self.checks
          program.runs.Plan.extends_loop3 { start := i6, «end» := i7 }
            self.checks done1 good2
        else ok false
      else ok false
    else ok false
  else ok false

end seed_engine
