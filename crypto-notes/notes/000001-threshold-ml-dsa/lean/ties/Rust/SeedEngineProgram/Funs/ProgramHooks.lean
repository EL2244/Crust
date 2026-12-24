-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineProgram.Types
import Rust.SeedEngineProgram.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::sealed::{seed_engine::program::Program}::enrol]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Program.enrol
  (self : program.Program) : Result program.Program := do
  match self.plan.seals with
  | none => ok self
  | some seals =>
    if seals.on
    then
      let i := alloc.vec.Vec.len self.plan.steps
      let v ← alloc.vec.Vec.push seals.forced i
      ok
        {
          self
            with
            plan :=
              { self.plan with seals := (some { seals with forced := v }) }
        }
    else ok self

/-- [seed_engine::program::firm::{seed_engine::program::Program}::widens]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.widens_loop0.body
  (v : alloc.vec.Vec program.Node) (bits : Std.Usize)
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
    let b ← program.firm.within n.ring bits
    ok (cont (iter1, good && b))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::widens]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.widens_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (bits : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Program.widens_loop0.body v bits iter1
      good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::widens]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.widens_loop1.body
  (v : alloc.vec.Vec program.Step) (b : Bool) (bits : Std.Usize)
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
    let b1 ← program.firm.opens_wide s b bits
    ok (cont (iter1, good && b1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::widens]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.widens_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (b : Bool) (bits : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Program.widens_loop1.body v b bits
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::widens]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.widens
  (self : program.Program) : Result (Bool × program.Program) := do
  let bits ← lift (core.option.Option.unwrap_or self.wide 0#usize)
  let good := core.option.Option.is_some self.plan.firm
  let i := alloc.vec.Vec.len self.plan.nodes
  let good1 ←
    program.firm.Program.widens_loop0 { start := 0#usize, «end» := i }
      self.plan.nodes bits good
  let i1 := alloc.vec.Vec.len self.plan.steps
  let good2 ←
    program.firm.Program.widens_loop1 { start := 0#usize, «end» := i1 }
      self.plan.steps self.plan.run bits good1
  let o ←
    match self.plan.firm with
    | none => ok none
    | some firm1 => ok (some { firm1 with wide := bits })
  if good2
  then
    ok (decide (bits <= 22#usize), { self with plan := { self.plan with firm := o } })
  else ok (false, { self with plan := { self.plan with firm := o } })

/-- [seed_engine::program::firm::{seed_engine::program::Program}::spans]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.spans
  (self : program.Program) (slot : Std.Usize) : Result Bool := do
  match self.plan.firm with
  | none => ok true
  | some firm1 =>
    if self.plan.run
    then ok true
    else if firm1.span > 1#usize
         then ok (slot < firm1.span)
         else ok false

/-- [seed_engine::program::firm::{seed_engine::program::Program}::admits_firm]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.admits_firm
  (self : program.Program) («at» : Std.Usize) : Result Bool := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let p ← program.firm.linear_or_small step
  let s := alloc.vec.Vec.deref self.plan.steps
  let kept ← program.firm.kept_before s step.round
  let (linear, small1) := p
  let b ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Kept
  let b1 ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Open
  let b2 ← alloc.vec.Vec.is_empty Global step.also
  let b3 ← program.firm.Plan.is_bare self.plan «at»
  if b3
  then
    let b4 ← program.firm.Plan.after_reveal self.plan step.round
    ok (((((b || b1) && b2) && (¬ small1)) && (¬ kept)) && b4)
  else
    let b4 := core.option.Option.is_some step.packed
    let b5 ←
      program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Open
    ok (((((b || b1) && b2) && (¬ small1)) && (step.senders =
      self.plan.parties.preparers)) && ((¬ (b4 && b5)) || (linear &&
      (step.round = 1#usize))))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::admits_upto]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.admits_upto_loop.body
  (self : program.Program) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let b ← program.firm.Program.admits_firm self i
    ok (cont (iter1, good && b))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::admits_upto]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.admits_upto_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Program.admits_upto_loop.body self
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::admits_upto]:
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Program.admits_upto
  (self : program.Program) (count : Std.Usize) : Result Bool := do
  program.firm.Program.admits_upto_loop { start := 0#usize, «end» := count }
    self true

/-- [seed_engine::program::firm::{seed_engine::program::Program}::admits_firm_run]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.admits_firm_run
  (self : program.Program) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.plan.checks
  let i := alloc.vec.Vec.len self.plan.steps
  let b1 ← program.firm.Program.admits_upto self i
  ok (b && b1)

end seed_engine
