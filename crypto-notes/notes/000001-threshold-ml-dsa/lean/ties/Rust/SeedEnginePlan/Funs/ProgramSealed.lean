-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.Program
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SliceEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::sealed::{impl core::clone::Clone for seed_engine::program::sealed::Seals}::clone]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Seals.Insts.CoreCloneClone.clone
  (self : program.sealed.Seals) : Result program.sealed.Seals := do
  let i ← lift (core.clone.impls.CloneU32.clone self.guards)
  let b ← lift (core.clone.impls.CloneBool.clone self.lean)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.forced
  let b1 ← lift (core.clone.impls.CloneBool.clone self.on)
  ok { guards := i, lean := b, forced := v, on := b1 }

/-- Trait implementation: [seed_engine::program::sealed::{impl core::clone::Clone for seed_engine::program::sealed::Seals}]
    Source: 'seed-engine/src/program/sealed.rs' -/
@[reducible]
def _root_.seed_engine.program.sealed.Seals.Insts.CoreCloneClone : core.clone.Clone
  program.sealed.Seals := {
  clone := program.sealed.Seals.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::sealed::{impl core::marker::StructuralPartialEq for seed_engine::program::sealed::Seals}]
    Source: 'seed-engine/src/program/sealed.rs' -/
@[reducible]
def _root_.seed_engine.program.sealed.Seals.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.sealed.Seals := {
}

/-- [seed_engine::program::sealed::{impl core::cmp::PartialEq<seed_engine::program::sealed::Seals> for seed_engine::program::sealed::Seals}::eq]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Seals.Insts.CoreCmpPartialEqSeals.eq
  (self : program.sealed.Seals) (other : program.sealed.Seals) :
  Result Bool
  := do
  if self.lean = other.lean
  then
    if self.on = other.on
    then
      if self.guards = other.guards
      then
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
          self.forced other.forced
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::sealed::{impl core::cmp::PartialEq<seed_engine::program::sealed::Seals> for seed_engine::program::sealed::Seals}]
    Source: 'seed-engine/src/program/sealed.rs' -/
@[reducible]
impl_def program.sealed.Seals.Insts.CoreCmpPartialEqSeals : core.cmp.PartialEq
  program.sealed.Seals program.sealed.Seals := {
  eq := program.sealed.Seals.Insts.CoreCmpPartialEqSeals.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.sealed.Seals.Insts.CoreCmpPartialEqSeals
}

/-- [seed_engine::program::sealed::{impl core::cmp::Eq for seed_engine::program::sealed::Seals}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Seals.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.sealed.Seals) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::sealed::{impl core::cmp::Eq for seed_engine::program::sealed::Seals}]
    Source: 'seed-engine/src/program/sealed.rs' -/
@[reducible]
def _root_.seed_engine.program.sealed.Seals.Insts.CoreCmpEq : core.cmp.Eq program.sealed.Seals
  := {
  partialEqInst := program.sealed.Seals.Insts.CoreCmpPartialEqSeals
  assert_fields_are_eq :=
    program.sealed.Seals.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::guards]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.guards (self : program.Plan) : Result Std.U32 := do
  match self.seals with
  | none => ok 0#u32
  | some seals => ok seals.guards

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::guarded_as]: loop body 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.sealed.Plan.guarded_as_loop0.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (parts : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    ok (cont (iter1, parts || (s.unseen != 0#u32)))

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::guarded_as]: loop 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.program.sealed.Plan.guarded_as_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (parts : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, parts1) => program.sealed.Plan.guarded_as_loop0.body v iter1
      parts1)
    (iter, parts)

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::guarded_as]: loop body 1:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.sealed.Plan.guarded_as_loop1.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (parts : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b : Bool ←
      match n.ring with
      | program.Ring.Bit => ok true
      | program.Ring.Residue => ok true
      | program.Ring.K => ok true
      | program.Ring.F => ok true
      | program.Ring.Z _ => ok false
      | program.Ring.L _ => ok false
      | program.Ring.P => ok false
      | program.Ring.Six => ok false
      | program.Ring.Short => ok true
      | program.Ring.P26 => ok true
      | program.Ring.Large => ok false
      | program.Ring.Large6 => ok false
    ok (cont (iter1, parts || (¬ b)))

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::guarded_as]: loop 1:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.program.sealed.Plan.guarded_as_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (parts : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, parts1) => program.sealed.Plan.guarded_as_loop1.body v iter1
      parts1)
    (iter, parts)

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::guarded_as]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.guarded_as
  (self : program.Plan) (keys1 : keys.Keys) : Result Bool := do
  let i := alloc.vec.Vec.len self.steps
  let parts ←
    program.sealed.Plan.guarded_as_loop0 { start := 0#usize, «end» := i }
      self.steps self.covered
  match self.seals with
  | none =>
    let b ← sealed.Keys.sealed keys1
    if b
    then
      let b1 ← alloc.vec.Vec.is_empty Global self.steps
      if b1
      then
        let b2 ← alloc.vec.Vec.is_empty Global self.lines
        if b2
        then ok (¬ self.run)
        else ok false
      else ok false
    else ok true
  | some seals =>
    let i1 ←
      if seals.lean
      then ok (alloc.vec.Vec.len self.nodes)
      else ok 0#usize
    let parts1 ←
      program.sealed.Plan.guarded_as_loop1 { start := 0#usize, «end» := i1 }
        self.nodes parts
    let b ← sealed.Keys.sealed keys1
    if b
    then ok (¬ parts1)
    else ok false

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::passed]: loop body 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.sealed.Plan.passed_loop.body
  (self : program.Plan) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ← r - 2#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.rounds i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.steps i2
    let b ←
      core.cmp.PartialEq.ne.trait_default
        program.Kind.Insts.CoreCmpPartialEqKind s.kind program.Kind.Kept
    ok (cont (iter1, good && b))

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::passed]: loop 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.program.sealed.Plan.passed_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan) (r : Std.Usize)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.sealed.Plan.passed_loop.body self r iter1
      good1)
    (iter, good)

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::passed]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.passed
  (self : program.Plan) (r : Std.Usize) : Result Bool := do
  let good : Bool ←
    if r > 1#usize
    then
      do
      let i ← r - 1#usize
      let o ← program.runs.Plan.verdict_in self i
      ok (core.option.Option.is_some o)
    else ok false
  let (self1, i) ←
    if good
    then
      do
      let i1 ← r - 2#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.rounds i1
      let i2 := alloc.vec.Vec.len v
      ok (self, i2)
    else ok (self, 0#usize)
  program.sealed.Plan.passed_loop { start := 0#usize, «end» := i } self1 r good

/-- [seed_engine::program::sealed::listed]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.listed (step : program.Step) : Result Bool := do
  match step.kind with
  | program.Kind.Input _ => ok true
  | program.Kind.Note _ => ok true
  | program.Kind.Kept => ok false
  | program.Kind.Open => ok false
  | program.Kind.Loose _ => ok false
  | program.Kind.Sum => ok false
  | program.Kind.Cut _ => ok true

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::free]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.free
  (self : program.Plan) (seals : program.sealed.Seals) (step : program.Step) :
  Result Bool
  := do
  let b ← program.sealed.listed step
  let «open» ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Open
  let (seals1, whole) ←
    if ¬ b
    then
      let b1 := core.option.Option.is_none step.packed
      if b1
      then
        do
        let i ← lift (~~~ step.senders)
        let i1 ← lift (seals.guards &&& i)
        ok (seals, decide (i1 = 0#u32))
      else ok (seals, false)
    else ok (seals, false)
  let lean : Bool ←
    if seals1.lean
    then ok (core.option.Option.is_some step.packed)
    else ok false
  if self.run
  then
    if whole
    then ok true
    else
      if «open»
      then program.sealed.Plan.passed self step.round
      else ok false
  else
    if whole
    then ok true
    else if lean
         then ok true
         else ok (step.round = 1#usize)

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::sealers_at]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.sealers_at
  (self : program.Plan) (place : Std.Usize) : Result Std.U32 := do
  match self.seals with
  | none => ok 0#u32
  | some seals =>
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.steps place
    let b ← program.sealed.Plan.free self seals step
    if b
    then
      let s := alloc.vec.Vec.deref seals.forced
      let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s place
      if b1
      then ok step.senders
      else ok 0#u32
    else ok step.senders

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::listers_at]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.listers_at
  (self : program.Plan) (place : Std.Usize) : Result Std.U32 := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.steps place
  let b ← program.sealed.listed s
  if b
  then
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.steps place
    ok s1.senders
  else ok 0#u32

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::sealers_among]: loop body 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.sealed.Plan.sealers_among_loop.body
  (self : program.Plan) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Std.U32) (lists : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, lists))
  | some i =>
    let i1 ← Slice.index_usize places i
    let i2 ← program.sealed.Plan.sealers_at self i1
    let all1 ← lift (all ||| i2)
    let i3 ← Slice.index_usize places i
    let i4 ← program.sealed.Plan.listers_at self i3
    let lists1 ← lift (lists ||| i4)
    ok (cont (iter1, all1, lists1))

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::sealers_among]: loop 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.program.sealed.Plan.sealers_among_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (places : Slice Std.Usize) (all : Std.U32) (lists : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, all1, lists1) => program.sealed.Plan.sealers_among_loop.body
      self places iter1 all1 lists1)
    (iter, all, lists)

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::sealers_among]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.sealers_among
  (self : program.Plan) (places : Slice Std.Usize) :
  Result (Std.U32 × Std.U32)
  := do
  let i := Slice.len places
  let (all, lists) ←
    program.sealed.Plan.sealers_among_loop { start := 0#usize, «end» := i }
      self places 0#u32 0#u32
  let i1 ← lift (all &&& lists)
  ok (all, i1)

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::sealers]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.sealers
  (self : program.Plan) (r : Std.Usize) : Result (Std.U32 × Std.U32) := do
  let b := core.option.Option.is_none self.seals
  if b
  then ok (0#u32, 0#u32)
  else
    let i ← r - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.rounds i
    let s := alloc.vec.Vec.deref v
    program.sealed.Plan.sealers_among self s

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::tags_sent]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.tags_sent
  (self : program.Plan) (r : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let (i, _) ← program.sealed.Plan.sealers self r
  let i1 ← 1#u32 <<< j
  let i2 ← lift (~~~ i1)
  let others ← lift (i &&& i2)
  let i3 ← program.sealed.Plan.guards self
  let i4 ← i3 >>> j
  let i5 ← lift (i4 &&& 1#u32)
  let i6 ← lift (UScalar.cast .Usize i5)
  let i7 ← 32#usize * i6
  let i8 ← core.num.U32.count_ones others
  let i9 ← lift (UScalar.cast .Usize i8)
  i7 * i9

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::sum_replied]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.sum_replied
  (self : program.Plan) (r : Std.Usize) (v : Std.Usize) :
  Result Std.Usize
  := do
  let (_, i) ← program.sealed.Plan.sealers self r
  let i1 ← i >>> v
  let i2 ← lift (i1 &&& 1#u32)
  let i3 ← lift (UScalar.cast .Usize i2)
  32#usize * i3

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::extends_seals]: loop body 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.sealed.Plan.extends_seals_loop.body
  (v : alloc.vec.Vec program.Step) (v1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let i2 := alloc.vec.Vec.len v
    ok (cont (iter1, good && (i1 >= i2)))

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::extends_seals]: loop 0:
    Source: 'seed-engine/src/program/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.program.sealed.Plan.extends_seals_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.sealed.Plan.extends_seals_loop.body v v1
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::sealed::{seed_engine::program::Plan}::extends_seals]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Plan.extends_seals
  (self : program.Plan) (old : program.Plan) : Result Bool := do
  match self.seals with
  | none => match old.seals with
            | none => ok true
            | some _ => ok false
  | some new =>
    match old.seals with
    | none => ok false
    | some old_seals =>
      let good : Bool ←
        if new.guards = old_seals.guards
        then ok (new.lean = old_seals.lean)
        else ok false
      let s := alloc.vec.Vec.deref new.forced
      let s1 := alloc.vec.Vec.deref old_seals.forced
      let b ← core.slice.Slice.starts_with core.cmp.PartialEqUsize s s1
      let i := alloc.vec.Vec.len old_seals.forced
      let i1 := alloc.vec.Vec.len new.forced
      program.sealed.Plan.extends_seals_loop { start := i, «end» := i1 }
        old.steps new.forced (good && b)

end seed_engine
