-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.CoreSrcOption
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::{seed_engine::program::Plan}::ready]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.ready
  (self : program.Plan) (w : program.Wire) : Result Std.Usize := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.nodes w
  ok n.ready

/-- [seed_engine::program::larger]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.larger (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok b
  else ok a

/-- [seed_engine::program::{seed_engine::program::Plan}::ready_public]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.ready_public
  (self : program.Plan) (p : program.Public) : Result Std.Usize := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.publics p
  ok s.ready

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Wire}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Wire.Insts.CoreCloneClone.clone
  (self : program.Wire) : Result program.Wire := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Wire}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Wire.Insts.CoreCloneClone : core.clone.Clone program.Wire := {
  clone := program.Wire.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Place}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Place.Insts.CoreCloneClone.clone
  (self : program.Place) : Result program.Place := do
  ok self

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Place> for seed_engine::program::Place}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Place.Insts.CoreCmpPartialEqPlace.eq
  (self : program.Place) (other : program.Place) : Result Bool := do
  ok (self = other)

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Wire> for seed_engine::program::Wire}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Wire.Insts.CoreCmpPartialEqWire.eq
  (self : program.Wire) (other : program.Wire) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Place}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Place.Insts.CoreCloneClone : core.clone.Clone program.Place := {
  clone := program.Place.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Ring}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Ring.Insts.CoreCloneClone.clone
  (self : program.Ring) : Result program.Ring := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Place> for seed_engine::program::Place}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Place.Insts.CoreCmpPartialEqPlace : core.cmp.PartialEq
  program.Place program.Place := {
  eq := program.Place.Insts.CoreCmpPartialEqPlace.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Place.Insts.CoreCmpPartialEqPlace
}

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Wire> for seed_engine::program::Wire}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Wire.Insts.CoreCmpPartialEqWire : core.cmp.PartialEq
  program.Wire program.Wire := {
  eq := program.Wire.Insts.CoreCmpPartialEqWire.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Wire.Insts.CoreCmpPartialEqWire
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Ring> for seed_engine::program::Ring}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Ring.Insts.CoreCmpPartialEqRing.eq
  (self : program.Ring) (other : program.Ring) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Ring.Bit => ok true
    | program.Ring.Residue => ok true
    | program.Ring.K => ok true
    | program.Ring.F => ok true
    | program.Ring.Z __self_0 =>
      match other with
      | program.Ring.Bit => ok true
      | program.Ring.Residue => ok true
      | program.Ring.K => ok true
      | program.Ring.F => ok true
      | program.Ring.Z __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Ring.L _ => ok true
      | program.Ring.P => ok true
      | program.Ring.Six => ok true
      | program.Ring.Short => ok true
      | program.Ring.P26 => ok true
      | program.Ring.Large => ok true
      | program.Ring.Large6 => ok true
    | program.Ring.L __self_0 =>
      match other with
      | program.Ring.Bit => ok true
      | program.Ring.Residue => ok true
      | program.Ring.K => ok true
      | program.Ring.F => ok true
      | program.Ring.Z _ => ok true
      | program.Ring.L __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Ring.P => ok true
      | program.Ring.Six => ok true
      | program.Ring.Short => ok true
      | program.Ring.P26 => ok true
      | program.Ring.Large => ok true
      | program.Ring.Large6 => ok true
    | program.Ring.P => ok true
    | program.Ring.Six => ok true
    | program.Ring.Short => ok true
    | program.Ring.P26 => ok true
    | program.Ring.Large => ok true
    | program.Ring.Large6 => ok true
  else ok false

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Tie> for seed_engine::program::Tie}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Tie.Insts.CoreCmpPartialEqTie.eq
  (self : program.Tie) (other : program.Tie) : Result Bool := do
  ok (self = other)

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Cut> for seed_engine::program::Cut}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Cut.Insts.CoreCmpPartialEqCut.eq
  (self : program.Cut) (other : program.Cut) : Result Bool := do
  if self.offset = other.offset
  then
    if self.group = other.group
    then
      if self.bits = other.bits
      then ok (self.kept = other.kept)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Cut> for seed_engine::program::Cut}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Cut.Insts.CoreCmpPartialEqCut : core.cmp.PartialEq program.Cut
  program.Cut := {
  eq := program.Cut.Insts.CoreCmpPartialEqCut.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Cut.Insts.CoreCmpPartialEqCut
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Kind> for seed_engine::program::Kind}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : program.Kind) (other : program.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Kind.Input __self_0 =>
      match other with
      | program.Kind.Input __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Kind.Note _ => ok true
      | program.Kind.Kept => ok true
      | program.Kind.Open => ok true
      | program.Kind.Loose _ => ok true
      | program.Kind.Sum => ok true
      | program.Kind.Cut _ => ok true
    | program.Kind.Note __self_0 =>
      match other with
      | program.Kind.Input _ => ok true
      | program.Kind.Note __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Kind.Kept => ok true
      | program.Kind.Open => ok true
      | program.Kind.Loose _ => ok true
      | program.Kind.Sum => ok true
      | program.Kind.Cut _ => ok true
    | program.Kind.Kept => ok true
    | program.Kind.Open => ok true
    | program.Kind.Loose __self_0 =>
      match other with
      | program.Kind.Input _ => ok true
      | program.Kind.Note _ => ok true
      | program.Kind.Kept => ok true
      | program.Kind.Open => ok true
      | program.Kind.Loose __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Kind.Sum => ok true
      | program.Kind.Cut _ => ok true
    | program.Kind.Sum => ok true
    | program.Kind.Cut __self_0 =>
      match other with
      | program.Kind.Input _ => ok true
      | program.Kind.Note _ => ok true
      | program.Kind.Kept => ok true
      | program.Kind.Open => ok true
      | program.Kind.Loose _ => ok true
      | program.Kind.Sum => ok true
      | program.Kind.Cut __arg1_0 =>
        program.Cut.Insts.CoreCmpPartialEqCut.eq __self_0 __arg1_0
  else ok false

/-- [seed_engine::program::{seed_engine::program::Ring}::whole]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Ring.whole (self : program.Ring) : Result Bool := do
  match self with
  | program.Ring.Bit => ok false
  | program.Ring.Residue => ok false
  | program.Ring.K => ok true
  | program.Ring.F => ok true
  | program.Ring.Z _ => ok false
  | program.Ring.L _ => ok true
  | program.Ring.P => ok false
  | program.Ring.Six => ok true
  | program.Ring.Short => ok false
  | program.Ring.P26 => ok true
  | program.Ring.Large => ok false
  | program.Ring.Large6 => ok true

/-- [seed_engine::program::{seed_engine::program::Ring}::bytes]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Ring.bytes
  (self : program.Ring) (count : Std.Usize) : Result Std.Usize := do
  match self with
  | program.Ring.Bit => wire.bytes count 1#usize
  | program.Ring.Residue => wire.bytes count 23#usize
  | program.Ring.K => 32#usize * count
  | program.Ring.F => 32#usize * count
  | program.Ring.Z n => wire.bytes count n
  | program.Ring.L n => let i ← 32#usize * n
                        i * count
  | program.Ring.P => wire.bytes count 49#usize
  | program.Ring.Six => prime.Six.BYTES * count
  | program.Ring.Short => wire.bytes count 10#usize
  | program.Ring.P26 => wire.bytes count 260#usize
  | program.Ring.Large => wire.bytes count 49#usize
  | program.Ring.Large6 => let i ← 6#usize * count
                           wire.bytes i 49#usize

/-- [seed_engine::program::{seed_engine::program::Step}::size]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Step.size (self : program.Step) : Result Std.Usize := do
  match self.kind with
  | program.Kind.Input _ => program.Ring.bytes self.ring self.count
  | program.Kind.Note _ => program.Ring.bytes self.ring self.count
  | program.Kind.Kept => program.Ring.bytes self.ring self.count
  | program.Kind.Open => program.Ring.bytes self.ring self.count
  | program.Kind.Loose _ => program.Ring.bytes self.ring self.count
  | program.Kind.Sum => program.Ring.bytes self.ring self.count
  | program.Kind.Cut cut =>
    let i ← self.count / cut.group
    let i1 ← wire.bytes i 1#usize
    let i2 ← wire.bytes self.count cut.bits
    i1 + i2

/-- [seed_engine::program::{seed_engine::program::Plan}::rounds]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.impl.rounds (self : program.Plan) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.rounds)

/-- [seed_engine::program::{seed_engine::program::Plan}::terms]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.impl.terms (self : program.Plan) : Result keys.Terms := do
  ok self.terms

/-- [seed_engine::program::{seed_engine::program::Ring}::elements]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Ring.elements_loop.body
  (rings : Slice program.Ring) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let r ← Slice.index_usize rings i
    let i1 ← program.Ring.bytes r 1#usize
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [seed_engine::program::{seed_engine::program::Ring}::elements]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Ring.elements_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.Ring.elements_loop.body rings iter1 sum1)
    (iter, sum)

/-- [seed_engine::program::{seed_engine::program::Ring}::elements]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Ring.elements (rings : Slice program.Ring) : Result Std.Usize := do
  let i := Slice.len rings
  program.Ring.elements_loop { start := 0#usize, «end» := i } rings 0#usize

/-- [seed_engine::program::parts::{seed_engine::program::Plan}::parts_in]: loop body 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.parts.Plan.parts_in_loop.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i2
    if step.unseen != 0#u32
    then
      let i3 := alloc.vec.Vec.len out
      let i4 ← step.part + 1#usize
      let i5 ← program.larger i3 i4
      let out1 ← alloc.vec.Vec.resize core.clone.CloneU32 out i5 0#u32
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out1 step.part
      let out2 := index_mut_back step.unseen
      ok (cont (iter1, out2))
    else ok (cont (iter1, out))

/-- [seed_engine::program::parts::{seed_engine::program::Plan}::parts_in]: loop 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.program.parts.Plan.parts_in_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => program.parts.Plan.parts_in_loop.body v v1 r iter1
      out1)
    (iter, out)

/-- [seed_engine::program::parts::{seed_engine::program::Plan}::parts_in]:
    Source: 'seed-engine/src/program/parts.rs' -/
def _root_.seed_engine.program.parts.Plan.parts_in
  (self : program.Plan) (r : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i ← r - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.rounds i
  let i1 := alloc.vec.Vec.len v
  program.parts.Plan.parts_in_loop { start := 0#usize, «end» := i1 } 
    self.steps self.rounds r (alloc.vec.Vec.new Std.U32)

/-- [seed_engine::program::{seed_engine::program::Unit}::bytes]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Unit.bytes
  (self : program.Unit) (len : Std.Usize) : Result Std.Usize := do
  match self with
  | program.Unit.Word => 8#usize * len
  | program.Unit.String => 4#usize * len
  | program.Unit.Number bytes => bytes * len
  | program.Unit.Up => 4#usize * len
  | program.Unit.Prime => 8#usize * len
  | program.Unit.Down => 8#usize * len
  | program.Unit.Small => 4#usize * len
  | program.Unit.Short =>
    let i ← core.num.Usize.div_ceil len 3#usize
    4#usize * i
  | program.Unit.Large => 8#usize * len

/-- [seed_engine::program::{seed_engine::program::Unit}::blocks]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Unit.blocks
  (self : program.Unit) (len : Std.Usize) : Result Std.Usize := do
  let i ← program.Unit.bytes self len
  core.num.Usize.div_ceil i 16#usize

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Unit> for seed_engine::program::Unit}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Unit.Insts.CoreCmpPartialEqUnit.eq
  (self : program.Unit) (other : program.Unit) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Unit.Word => ok true
    | program.Unit.String => ok true
    | program.Unit.Number __self_0 =>
      match other with
      | program.Unit.Word => ok true
      | program.Unit.String => ok true
      | program.Unit.Number __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | program.Unit.Up => ok true
      | program.Unit.Prime => ok true
      | program.Unit.Down => ok true
      | program.Unit.Small => ok true
      | program.Unit.Short => ok true
      | program.Unit.Large => ok true
    | program.Unit.Up => ok true
    | program.Unit.Prime => ok true
    | program.Unit.Down => ok true
    | program.Unit.Small => ok true
    | program.Unit.Short => ok true
    | program.Unit.Large => ok true
  else ok false

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Use> for seed_engine::program::Use}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Use.Insts.CoreCmpPartialEqUse.eq
  (self : program.Use) (other : program.Use) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [seed_engine::program::runs::first_block]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.first_block_loop.body
  (regions : Slice program.Region) (stream : program.Use) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (start : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done start)
  | some k1 =>
    let other ← Slice.index_usize regions k1
    let b ← program.Use.Insts.CoreCmpPartialEqUse.eq other.stream stream
    if b
    then
      let b1 ←
        Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
          core.cmp.PartialEqUsize other.name (i, i1)
      if b1
      then
        let i2 ← other.start >>> 32#i32
        let i3 ← start >>> 32#i32
        if i2 = i3
        then
          let i4 ← program.Unit.blocks other.unit other.len
          let i5 ← other.start + i4
          let start1 ← program.larger start i5
          ok (cont (iter1, start1))
        else ok (cont (iter1, start))
      else ok (cont (iter1, start))
    else ok (cont (iter1, start))

/-- [seed_engine::program::runs::first_block]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.first_block_loop
  (iter : core.ops.range.Range Std.Usize) (regions : Slice program.Region)
  (stream : program.Use) (i : Std.Usize) (i1 : Std.Usize) (start : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, start1) => program.runs.first_block_loop.body regions stream i
      i1 iter1 start1)
    (iter, start)

/-- [seed_engine::program::runs::first_block]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.first_block
  (regions : Slice program.Region) (i : Std.Usize) (stream : program.Use) :
  Result Std.Usize
  := do
  let r ← Slice.index_usize regions i
  match r.copy with
  | none =>
    let b ←
      program.Unit.Insts.CoreCmpPartialEqUnit.eq r.unit program.Unit.String
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let b1 ←
      program.Unit.Insts.CoreCmpPartialEqUnit.eq r.unit program.Unit.Short
    let i2 ← lift (UScalar.cast_fromBool .Usize b1)
    let i3 ← 2#usize * i2
    let «class» ← i1 + i3
    let (i4, i5) := r.name
    let i6 ← 4#usize * i5
    let i7 ← i6 + «class»
    let b2 : Bool ←
      match r.unit with
      | program.Unit.Word => ok false
      | program.Unit.String => ok false
      | program.Unit.Number _ => ok true
      | program.Unit.Up => ok false
      | program.Unit.Prime => ok false
      | program.Unit.Down => ok false
      | program.Unit.Small => ok false
      | program.Unit.Short => ok false
      | program.Unit.Large => ok false
    let i8 ← lift (UScalar.cast_fromBool .Usize b2)
    let i9 ← 3#usize * i8
    let i10 ← i7 + i9
    let start ← i10 <<< 32#i32
    program.runs.first_block_loop { start := 0#usize, «end» := i } regions
      stream i4 i5 start
  | some first => let r1 ← Slice.index_usize regions first
                  ok r1.start

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::verdict_in]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Plan.verdict_in_loop.body
  (v : alloc.vec.Vec program.runs.Checked) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.runs.Checked) v i
    if c.verdict = r
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::verdict_in]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Plan.verdict_in_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.runs.Checked) (r : Std.Usize)
  (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.runs.Plan.verdict_in_loop.body v r iter1
      out1)
    (iter, out)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::verdict_in]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Plan.verdict_in
  (self : program.Plan) (r : Std.Usize) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.checks
  program.runs.Plan.verdict_in_loop { start := 0#usize, «end» := i }
    self.checks r none

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::rings_in]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Plan.rings_in_loop.body
  (v : alloc.vec.Vec program.runs.Checked) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Ring) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Ring)) (alloc.vec.Vec program.Ring))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.runs.Checked) v c
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        c1.folds i
    let out1 ← alloc.vec.Vec.push out f.ring
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::rings_in]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Plan.rings_in_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.runs.Checked) (out : alloc.vec.Vec program.Ring)
  (c : Std.Usize) :
  Result (alloc.vec.Vec program.Ring)
  := do
  loop
    (fun (iter1, out1) => program.runs.Plan.rings_in_loop.body v c iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::rings_in]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Plan.rings_in
  (self : program.Plan) (r : Std.Usize) :
  Result (alloc.vec.Vec program.Ring)
  := do
  let out := alloc.vec.Vec.with_capacity program.Ring 3#usize
  let o ← program.runs.Plan.verdict_in self r
  match o with
  | none => ok out
  | some c =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.runs.Checked) self.checks c
    let i := alloc.vec.Vec.len c1.folds
    program.runs.Plan.rings_in_loop { start := 0#usize, «end» := i }
      self.checks out c

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::tail]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Plan.tail_loop.body
  (rings : alloc.vec.Vec program.Ring) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Ring)
        rings i
    let i1 ← program.Ring.bytes r 1#usize
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::tail]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Plan.tail_loop
  (iter : core.ops.range.Range Std.Usize) (rings : alloc.vec.Vec program.Ring)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.runs.Plan.tail_loop.body rings iter1 sum1)
    (iter, sum)

/-- [seed_engine::program::runs::{seed_engine::program::Plan}::tail]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Plan.tail
  (self : program.Plan) (r : Std.Usize) : Result Std.Usize := do
  let rings ← program.runs.Plan.rings_in self r
  let i := alloc.vec.Vec.len rings
  program.runs.Plan.tail_loop { start := 0#usize, «end» := i } rings 0#usize

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Kind> for seed_engine::program::Kind}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq
  program.Kind program.Kind := {
  eq := program.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Kind.Insts.CoreCmpPartialEqKind
}

/-- [seed_engine::program::SUMS]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.program.SUMS : Std.Usize := 9#usize

/-- [seed_engine::program::QUOTIENT_BITS]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.program.QUOTIENT_BITS : Std.Usize := 43#usize

/-- [seed_engine::program::MOST_NUMBERS]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.program.MOST_NUMBERS : Result Std.Usize := 1#usize <<< 20#i32

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Ring}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Ring.Insts.CoreCloneClone : core.clone.Clone program.Ring := {
  clone := program.Ring.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Ring> for seed_engine::program::Ring}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Ring.Insts.CoreCmpPartialEqRing : core.cmp.PartialEq
  program.Ring program.Ring := {
  eq := program.Ring.Insts.CoreCmpPartialEqRing.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Ring.Insts.CoreCmpPartialEqRing
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Public}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Public.Insts.CoreCloneClone.clone
  (self : program.Public) : Result program.Public := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Public}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Public.Insts.CoreCloneClone : core.clone.Clone program.Public := {
  clone := program.Public.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Tie}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Tie.Insts.CoreCloneClone.clone
  (self : program.Tie) : Result program.Tie := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Tie}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Tie.Insts.CoreCloneClone : core.clone.Clone program.Tie := {
  clone := program.Tie.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::SHORT_SUMS]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.program.SHORT_SUMS : Std.Usize := 20#usize

/-- [seed_engine::program::SHORT_QUOTIENT_BITS]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.program.SHORT_QUOTIENT_BITS : Std.Usize := 31#usize

/-- [seed_engine::program::{seed_engine::program::View}::entry]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.View.entry
  (self : program.View) (i : Std.Usize) (b : Std.Usize) (count : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i1 ← lift (UScalar.hcast .Isize i)
  let i2 ← i1 * self.row
  let i3 ← self.start + i2
  let i4 ← lift (UScalar.hcast .Isize b)
  let i5 ← i4 * self.step
  let «at» ← i3 + i5
  if 0#isize <= «at»
  then
    let i6 ← lift (UScalar.hcast .Isize count)
    if «at» < i6
    then let i7 ← lift (IScalar.hcast .Usize «at»)
         ok (some i7)
    else ok none
  else ok none

/-- [seed_engine::program::{seed_engine::program::Dot}::checked]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Dot.checked
  (self : program.Dot) (pack : Std.Usize) :
  Result (program.Dot × program.View)
  := do
  let cols ← lift (UScalar.hcast .Isize self.cols)
  if self.cols < self.rows
  then
    if self.rows <= pack
    then
      ok
        ({
           self
             with
             left := self.right,
             right := self.left,
             rows := self.cols,
             cols := self.rows
         }, { self.right with start := 0#isize, row := cols, step := 1#isize })
    else
      ok (self,
        { self.left with start := 0#isize, row := 1#isize, step := cols })
  else
    ok (self,
      { self.left with start := 0#isize, row := 1#isize, step := cols })

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Factors}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Factors.Insts.CoreCloneClone.clone
  (self : program.Factors) : Result program.Factors := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Factors}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Factors.Insts.CoreCloneClone : core.clone.Clone program.Factors
  := {
  clone := program.Factors.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Family}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Family.Insts.CoreCloneClone.clone
  (self : program.Family) : Result program.Family := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Family}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Family.Insts.CoreCloneClone : core.clone.Clone program.Family := {
  clone := program.Family.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{seed_engine::program::Family}::holds]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Family.holds
  (self : program.Family) (set : Std.U32) : Result Bool := do
  match self with
  | program.Family.All => ok true
  | program.Family.Known owner within =>
    let i ← set >>> owner
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then let i2 ← lift (set &&& within)
         ok (i2 = within)
    else ok false
  | program.Family.One u => ok (set = u)

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Use}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Use.Insts.CoreCloneClone.clone
  (self : program.Use) : Result program.Use := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Use}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Use.Insts.CoreCloneClone : core.clone.Clone program.Use := {
  clone := program.Use.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Unit}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Unit.Insts.CoreCloneClone.clone
  (self : program.Unit) : Result program.Unit := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Unit}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Unit.Insts.CoreCloneClone : core.clone.Clone program.Unit := {
  clone := program.Unit.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Form}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Form.Insts.CoreCloneClone.clone
  (self : program.Form) : Result program.Form := do
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (program.Wire × program.Wire))
      self.products
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Wire.Insts.CoreCloneClone self.linear
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone (BuiltinClone (program.Wire ×
      program.Wire)) self.star
  ok { products := v, linear := o, star := o1 }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Form}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Form.Insts.CoreCloneClone : core.clone.Clone program.Form := {
  clone := program.Form.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{seed_engine::program::Form}::product]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Form.product
  (a : program.Wire) (b : program.Wire) (linear : Option program.Wire) :
  Result program.Form
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (a, b) ] : Array
      (program.Wire × program.Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok { products := ret, linear, star := none }

/-- [seed_engine::program::{seed_engine::program::Form}::linear]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Form.impl.linear (a : program.Wire) : Result program.Form := do
  ok
    {
      products := (alloc.vec.Vec.new (program.Wire × program.Wire)),
      linear := (some a),
      star := none
    }

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Cut}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Cut.Insts.CoreCloneClone.clone
  (self : program.Cut) : Result program.Cut := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Cut}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Cut.Insts.CoreCloneClone : core.clone.Clone program.Cut := {
  clone := program.Cut.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Kind}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Kind.Insts.CoreCloneClone.clone
  (self : program.Kind) : Result program.Kind := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Kind}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Kind.Insts.CoreCloneClone : core.clone.Clone program.Kind := {
  clone := program.Kind.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{seed_engine::program::Line}::plain]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Line.plain
  (p : (program.Ring × Std.Usize)) (form : program.Form)
  (p1 : ((Option program.Wire) × (Option program.Public)))
  (slot : Option Std.Usize) (rule1 : Std.U64) :
  Result program.Line
  := do
  let (ring, count) := p
  let (wire1, «public») := p1
  ok
    {
      ring,
      count,
      form,
      wire := wire1,
      «public»,
      slot,
      rule := rule1,
      dot := none,
      parts := (alloc.vec.Vec.new program.Wire),
      «name» := 0#usize
    }

/-- [seed_engine::program::{seed_engine::program::Line}::groups]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Line.groups
  (self : program.Line) (pack : Std.Usize) : Result Std.Usize := do
  match self.dot with
  | none => core.num.Usize.div_ceil self.count pack
  | some dot => let (d, _) ← program.Dot.checked dot pack
                d.rows * dot.outer

/-- [seed_engine::program::{seed_engine::program::Line}::joined]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Line.joined (self : program.Line) : Result Std.Usize := do
  match self.dot with
  | none => ok 0#usize
  | some dot => dot.inner * dot.outer

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Modulus}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Modulus.Insts.CoreCloneClone.clone
  (self : program.Modulus) : Result program.Modulus := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Modulus}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Modulus.Insts.CoreCloneClone : core.clone.Clone program.Modulus
  := {
  clone := program.Modulus.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::MODULI]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.program.MODULI : Array program.Modulus 2#usize :=
  Array.make 2#usize [
    {
      ring := program.Ring.Residue,
      check := program.Ring.F,
      value := mldsa.ring.Q,
      sums := program.SUMS,
      bits := 23#usize,
      quotient := program.QUOTIENT_BITS
    },
    {
      ring := program.Ring.Short,
      check := program.Ring.P26,
      value := fp.MOD,
      sums := program.SHORT_SUMS,
      bits := 10#usize,
      quotient := program.SHORT_QUOTIENT_BITS
    }
    ]

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Sums}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Sums.Insts.CoreCloneClone.clone
  (self : program.Sums) : Result program.Sums := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Sums}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Sums.Insts.CoreCloneClone : core.clone.Clone program.Sums := {
  clone := program.Sums.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Parties}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Parties.Insts.CoreCloneClone.clone
  (self : program.Parties) : Result program.Parties := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Parties}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Parties.Insts.CoreCloneClone : core.clone.Clone program.Parties
  := {
  clone := program.Parties.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{seed_engine::program::Program}::ready]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.ready
  (self : program.Program) (w : program.Wire) : Result Std.Usize := do
  program.Plan.ready self.plan w

/-- [seed_engine::program::{seed_engine::program::Program}::ready_public]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.ready_public
  (self : program.Program) (p : program.Public) : Result Std.Usize := do
  program.Plan.ready_public self.plan p

/-- [seed_engine::program::{seed_engine::program::Program}::count]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.count
  (self : program.Program) (w : program.Wire) : Result Std.Usize := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  ok n.count

/-- [seed_engine::program::{seed_engine::program::Step}::sent]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Step.sent (self : program.Step) : Result Std.Usize := do
  let b := core.option.Option.is_some self.packed
  if b
  then ok 0#usize
  else program.Step.size self

/-- [seed_engine::program::{seed_engine::program::Step}::replied]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Step.replied
  (self : program.Step) (v : Std.Usize) : Result Std.Usize := do
  match self.kind with
  | program.Kind.Input p =>
    let i ← lift (UScalar.cast_fromBool .Usize (p != v))
    let i1 ← program.Step.sent self
    i * i1
  | program.Kind.Note p =>
    let i ← lift (UScalar.cast_fromBool .Usize (p != v))
    let i1 ← program.Step.sent self
    i * i1
  | program.Kind.Kept =>
    let i ← self.unseen >>> v
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (i1 ^^^ 1#u32)
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← program.Step.size self
    i3 * i4
  | program.Kind.Open =>
    let i ← self.unseen >>> v
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (i1 ^^^ 1#u32)
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← program.Step.size self
    i3 * i4
  | program.Kind.Loose target =>
    let i ← lift (UScalar.cast_fromBool .Usize (target = v))
    let i1 ← program.Step.sent self
    i * i1
  | program.Kind.Sum =>
    let i ← self.unseen >>> v
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (i1 ^^^ 1#u32)
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← program.Step.size self
    i3 * i4
  | program.Kind.Cut cut =>
    let i ← 1#u32 <<< v
    let i1 ← lift (~~~ i)
    let i2 ← lift (self.senders &&& i1)
    let i3 ← core.num.U32.count_ones i2
    let others ← lift (UScalar.cast .Usize i3)
    let i4 ← self.count / cut.group
    let i5 ← wire.bytes i4 1#usize
    let i6 ← others * i5
    let i7 ← wire.bytes self.count cut.kept
    i6 + i7

/-- [seed_engine::program::{seed_engine::program::Plan}::JOIN]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.program.Plan.JOIN : Bool := true

/-- [seed_engine::program::{seed_engine::program::Plan}::VERDICT]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.program.Plan.VERDICT : Bool := false

/-- [seed_engine::program::{seed_engine::program::Plan}::count]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.count
  (self : program.Plan) (w : program.Wire) : Result Std.Usize := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.nodes w
  ok n.count

/-- [seed_engine::program::{seed_engine::program::Plan}::tied]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.tied_loop.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (tie : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done sum)
  | some k1 =>
    let v11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v5 tie
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v11 k1
    let i3 ←
      program.Plan.count
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } w
    let sum1 ← sum + i3
    ok (cont (iter1, sum1))

/-- [seed_engine::program::{seed_engine::program::Plan}::tied]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.tied_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (tie : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.Plan.tied_loop.body t p v v1 v2 v3 v4 v5 v6
      v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 tie iter1 sum1)
    (iter, sum)

/-- [seed_engine::program::{seed_engine::program::Plan}::tied]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.tied
  (self : program.Plan) (tie : Std.Usize) : Result Std.Usize := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      program.Wire)) self.ties tie
  let i := alloc.vec.Vec.len v
  program.Plan.tied_loop { start := 0#usize, «end» := i } self.terms
    self.parties self.nodes self.steps self.publics self.lines self.regions
    self.ties self.numbers self.factors self.factors_ready self.own_wires
    self.link self.weighed self.folds self.run self.checks self.covered
    self.rounds self.firm self.seals tie 0#usize

/-- [seed_engine::program::{seed_engine::program::Plan}::modulus]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.modulus
  (self : program.Plan) (tie : Std.Usize) : Result Std.Usize := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      program.Wire)) self.ties tie
  let b ← alloc.vec.Vec.is_empty Global v
  let b1 : Bool ←
    if b
    then ok false
    else
      do
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec program.Wire)) self.ties tie
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Wire) v1 0#usize
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.nodes w
      program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Short
  ok (UScalar.cast_fromBool .Usize b1)

/-- [seed_engine::program::{seed_engine::program::Plan}::linked]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.linked_loop0_loop0.body
  (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (b : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k1 =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v1 i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v2 k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v w
    ok (cont (iter1, b || (n.slot > 0#usize)))

/-- [seed_engine::program::{seed_engine::program::Plan}::linked]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.linked_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (b : Bool) (i : Std.Usize)
  :
  Result Bool
  := do
  loop
    (fun (iter1, b1) => program.Plan.linked_loop0_loop0.body v v1 i iter1 b1)
    (iter, b)

/-- [seed_engine::program::{seed_engine::program::Plan}::linked]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.linked_loop0.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (check1 : program.Ring) (iter : core.ops.range.Range Std.Usize) (b2 : Bool)
  (b3 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) (Bool ×
    Bool))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (b2, b3))
  | some i3 =>
    let i4 ←
      program.Plan.modulus
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } i3
    let m ← Array.index_usize program.MODULI i4
    let b4 ← program.Ring.Insts.CoreCmpPartialEqRing.eq m.check check1
    if b4
    then
      let v11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec program.Wire)) v5 i3
      let i5 := alloc.vec.Vec.len v11
      let b5 ←
        program.Plan.linked_loop0_loop0 { start := 0#usize, «end» := i5 } v v5
          b3 i3
      ok (cont (iter1, true, b5))
    else ok (cont (iter1, b2, b3))

/-- [seed_engine::program::{seed_engine::program::Plan}::linked]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.linked_loop0
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (check1 : program.Ring) (b2 : Bool) (b3 : Bool) :
  Result (Bool × Bool)
  := do
  loop
    (fun (iter1, b4, b5) => program.Plan.linked_loop0.body t p v v1 v2 v3 v4 v5
      v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 check1 iter1 b4 b5)
    (iter, b2, b3)

/-- [seed_engine::program::{seed_engine::program::Plan}::linked]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.linked
  (self : program.Plan) (check1 : program.Ring) : Result (Bool × Bool) := do
  let i := alloc.vec.Vec.len self.ties
  program.Plan.linked_loop0 { start := 0#usize, «end» := i } self.terms
    self.parties self.nodes self.steps self.publics self.lines self.regions
    self.ties self.numbers self.factors self.factors_ready self.own_wires
    self.link self.weighed self.folds self.run self.checks self.covered
    self.rounds self.firm self.seals check1 false false

/-- [seed_engine::program::{seed_engine::program::Plan}::rings]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.rings_loop.body
  (v : alloc.vec.Vec program.Folds) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec program.Ring) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Ring)) (alloc.vec.Vec program.Ring))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        v i
    let out1 ← alloc.vec.Vec.push out f.ring
    ok (cont (iter1, out1))

/-- [seed_engine::program::{seed_engine::program::Plan}::rings]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.rings_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Folds)
  (out : alloc.vec.Vec program.Ring) :
  Result (alloc.vec.Vec program.Ring)
  := do
  loop
    (fun (iter1, out1) => program.Plan.rings_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::program::{seed_engine::program::Plan}::rings]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.rings
  (self : program.Plan) : Result (alloc.vec.Vec program.Ring) := do
  let out := alloc.vec.Vec.with_capacity program.Ring 2#usize
  let i := alloc.vec.Vec.len self.folds
  program.Plan.rings_loop { start := 0#usize, «end» := i } self.folds out

/-- [seed_engine::program::{seed_engine::program::Plan}::verdict_bytes]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.verdict_bytes_loop.body
  (v : alloc.vec.Vec program.Folds) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        v i
    let i1 ← program.Ring.bytes f.ring 1#usize
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [seed_engine::program::{seed_engine::program::Plan}::verdict_bytes]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.verdict_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Folds)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.Plan.verdict_bytes_loop.body v iter1 sum1)
    (iter, sum)

/-- [seed_engine::program::{seed_engine::program::Plan}::verdict_bytes]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.verdict_bytes (self : program.Plan) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.folds
  program.Plan.verdict_bytes_loop { start := 0#usize, «end» := i } self.folds
    0#usize

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundles]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.ring_bundles_loop0.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes1)
  | some i =>
    let i1 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i2
    match step.packed with
    | none => ok (cont (iter1, lanes1))
    | some s =>
      match step.ring with
      | program.Ring.Bit => ok (cont (iter1, lanes1))
      | program.Ring.Residue => ok (cont (iter1, lanes1))
      | program.Ring.K => ok (cont (iter1, lanes1))
      | program.Ring.F => ok (cont (iter1, lanes1))
      | program.Ring.Z n =>
        let (v3, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) lanes1 n
        let (i3, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) v3 s
        let i4 ← i3 + step.count
        let v4 := index_mut_back1 i4
        let lanes2 := index_mut_back v4
        ok (cont (iter1, lanes2))
      | program.Ring.L _ => ok (cont (iter1, lanes1))
      | program.Ring.P => ok (cont (iter1, lanes1))
      | program.Ring.Six => ok (cont (iter1, lanes1))
      | program.Ring.Short => ok (cont (iter1, lanes1))
      | program.Ring.P26 => ok (cont (iter1, lanes1))
      | program.Ring.Large => ok (cont (iter1, lanes1))
      | program.Ring.Large6 => ok (cont (iter1, lanes1))

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundles]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.ring_bundles_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (lanes1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, lanes2) => program.Plan.ring_bundles_loop0.body v v1 r iter1
      lanes2)
    (iter, lanes1)

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundles]: loop body 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.ring_bundles_loop1_loop0.body
  (lanes1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done most)
  | some s =>
    let i1 ← 41#usize - i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) lanes1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let most1 ← program.larger most i2
    ok (cont (iter1, most1))

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundles]: loop 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.ring_bundles_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lanes1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (most : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, most1) => program.Plan.ring_bundles_loop1_loop0.body lanes1 i
      iter1 most1)
    (iter, most)

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundles]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.ring_bundles_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (lanes1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i3 =>
    let most ←
      program.Plan.ring_bundles_loop1_loop0 { start := 0#usize, «end» := i2 }
        lanes1 i3 0#usize
    if most > 0#usize
    then
      let i4 ← 41#usize - i3
      let s ←
        keys.Terms.small
          { n := i, f := i1, holders := a, long := l, slots := i2 }
      let i5 ← core.num.Usize.div_ceil most s.m
      let out1 ← alloc.vec.Vec.push out (i4, i5)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundles]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.ring_bundles_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (lanes1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => program.Plan.ring_bundles_loop1.body i i1 a l i2
      lanes1 iter1 out1)
    (iter, out)

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundles]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.ring_bundles
  (self : program.Plan) (r : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneUsize 0#usize self.terms.slots
  let lanes1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize) v
      42#usize
  let i ← r - 1#usize
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.rounds i
  let i1 := alloc.vec.Vec.len v1
  let lanes2 ←
    program.Plan.ring_bundles_loop0 { start := 0#usize, «end» := i1 }
      self.steps self.rounds r lanes1
  program.Plan.ring_bundles_loop1 { start := 0#usize, «end» := 42#usize }
    self.terms.n self.terms.f self.terms.holders self.terms.long
    self.terms.slots lanes2 (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundled]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.ring_bundled_loop.body
  (m : Std.Usize) (rings : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) rings i
    let i2 ← m * i1
    let (i3, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) rings i
    let i4 ← wire.bytes i2 i3
    let sum1 ← sum + i4
    ok (cont (iter1, sum1))

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundled]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.ring_bundled_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (rings : alloc.vec.Vec (Std.Usize × Std.Usize)) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => program.Plan.ring_bundled_loop.body m rings iter1
      sum1)
    (iter, sum)

/-- [seed_engine::program::{seed_engine::program::Plan}::ring_bundled]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.ring_bundled
  (self : program.Plan) (r : Std.Usize) : Result Std.Usize := do
  let s ← keys.Terms.small self.terms
  let rings ← program.Plan.ring_bundles self r
  let i := alloc.vec.Vec.len rings
  program.Plan.ring_bundled_loop { start := 0#usize, «end» := i } s.m rings
    0#usize

/-- [seed_engine::program::{seed_engine::program::Plan}::bundle]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.bundle_loop.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (ring : program.Ring) (iter : core.ops.range.Range Std.Usize)
  (lanes1 : alloc.vec.Vec Std.Usize) (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done most)
  | some i =>
    let i1 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i2
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring ring
    match step.packed with
    | none => ok (cont (iter1, lanes1, most))
    | some s =>
      if b
      then
        let (i3, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) lanes1 s
        let i4 ← i3 + step.count
        let lanes2 := index_mut_back i4
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            lanes2 s
        let most1 ← program.larger most i5
        ok (cont (iter1, lanes2, most1))
      else ok (cont (iter1, lanes1, most))

/-- [seed_engine::program::{seed_engine::program::Plan}::bundle]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.bundle_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (ring : program.Ring) (lanes1 : alloc.vec.Vec Std.Usize) (most : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, lanes2, most1) => program.Plan.bundle_loop.body v v1 r ring
      iter1 lanes2 most1)
    (iter, lanes1, most)

/-- [seed_engine::program::{seed_engine::program::Plan}::bundle]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.bundle
  (self : program.Plan) (r : Std.Usize) (ring : program.Ring) :
  Result Std.Usize
  := do
  let lanes1 ←
    alloc.vec.from_elem core.clone.CloneUsize 0#usize self.terms.slots
  let i ← r - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.rounds i
  let i1 := alloc.vec.Vec.len v
  let most ←
    program.Plan.bundle_loop { start := 0#usize, «end» := i1 } self.steps
      self.rounds r ring lanes1 0#usize
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  if b
  then
    let s ← keys.Terms.small self.terms
    let i2 ← 8#usize * s.m
    let i3 ← core.num.Usize.div_ceil most i2
    8#usize * i3
  else ok most

/-- [seed_engine::program::{seed_engine::program::Plan}::bundled]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.bundled
  (self : program.Plan) (r : Std.Usize) : Result Std.Usize := do
  let s ← keys.Terms.small self.terms
  let i ← program.Plan.bundle self r program.Ring.Bit
  let i1 ← s.m * i
  let bits ← i1 / 8#usize
  let i2 ← program.Plan.bundle self r program.Ring.Residue
  let residues ← program.Ring.bytes program.Ring.Residue i2
  let i3 ← bits + residues
  let i4 ← program.Plan.bundle self r program.Ring.Short
  let i5 ← program.Ring.bytes program.Ring.Short i4
  let i6 ← i3 + i5
  let i7 ← program.Plan.ring_bundled self r
  i6 + i7

/-- [seed_engine::program::{seed_engine::program::Plan}::parties]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.impl.parties
  (self : program.Plan) : Result program.Parties := do
  ok self.parties

/-- [seed_engine::program::{seed_engine::program::Plan}::targets]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.targets
  (self : program.Plan) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← lift (self.parties.preparers ||| self.parties.outsiders)
  program.members i

/-- [seed_engine::program::{seed_engine::program::Plan}::round]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.round
  (self : program.Plan) (p : program.Place) : Result Std.Usize := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.steps p
  ok s.round

/-- [seed_engine::program::{seed_engine::program::Plan}::weights_ready]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.weights_ready
  (self : program.Plan) : Result (Option Std.Usize) := do
  match self.link with
  | none => ok none
  | some link1 => let i ← link1.after + 1#usize
                  ok (some i)

/-- [seed_engine::program::{seed_engine::program::Plan}::rows]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.rows_loop.body
  (v : alloc.vec.Vec program.Line) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, i1))
  | some i2 =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v i2
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq l.ring program.Ring.Bit
    if b
    then
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Line) v i2
      let i3 ← i + l1.count
      ok (cont (iter1, i3, i1))
    else
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Line) v i2
      let i3 ← i1 + l1.count
      ok (cont (iter1, i, i3))

/-- [seed_engine::program::{seed_engine::program::Plan}::rows]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.rows_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Line)
  (i : Std.Usize) (i1 : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, i2, i3) => program.Plan.rows_loop.body v iter1 i2 i3)
    (iter, i, i1)

/-- [seed_engine::program::{seed_engine::program::Plan}::rows]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.rows
  (self : program.Plan) : Result (Std.Usize × Std.Usize) := do
  let i := alloc.vec.Vec.len self.lines
  program.Plan.rows_loop { start := 0#usize, «end» := i } self.lines 0#usize
    0#usize

end seed_engine
