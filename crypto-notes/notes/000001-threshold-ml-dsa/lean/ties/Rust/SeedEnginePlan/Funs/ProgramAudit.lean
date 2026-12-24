-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.Program
import Rust.SeedEnginePlan.Funs.ProgramFirm
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::audit::{impl core::default::Default for seed_engine::program::audit::Taken}::default]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Taken.Insts.CoreDefaultDefault.default
  : Result program.audit.Taken := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (program.Wire ×
      program.Wire)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (program.Public ×
      program.Public)
  ok { wires := v, publics := v1 }

/-- Trait implementation: [seed_engine::program::audit::{impl core::default::Default for seed_engine::program::audit::Taken}]
    Source: 'seed-engine/src/program/audit.rs' -/
@[reducible]
def _root_.seed_engine.program.audit.Taken.Insts.CoreDefaultDefault : core.default.Default
  program.audit.Taken := {
  default := program.audit.Taken.Insts.CoreDefaultDefault.default
}

/-- [seed_engine::program::audit::push_if]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.push_if
  (out : alloc.vec.Vec program.Wire) (w : Option program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  match w with
  | none => ok out
  | some w1 => alloc.vec.Vec.push out w1

/-- [seed_engine::program::audit::cover]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.cover_loop.body
  (lines : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («open» : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some i =>
    let i1 ← Slice.index_usize lines i
    let s ← Slice.update «open» i1 false
    ok (cont (iter1, s))

/-- [seed_engine::program::audit::cover]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.cover_loop
  (iter : core.ops.range.Range Std.Usize) («open» : Slice Bool)
  (lines : Slice Std.Usize) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, open1) => program.audit.cover_loop.body lines iter1 open1)
    (iter, «open»)

/-- [seed_engine::program::audit::cover]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.cover
  («open» : Slice Bool) (lines : Slice Std.Usize) : Result (Slice Bool) := do
  let i := Slice.len lines
  program.audit.cover_loop { start := 0#usize, «end» := i } «open» lines

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::all_ready]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Plan.all_ready_loop.body
  (self : program.Plan) (wires : Slice program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let w ← Slice.index_usize wires i
    let i1 ← program.Plan.ready self w
    let out1 ← program.larger out i1
    ok (cont (iter1, out1))

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::all_ready]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Plan.all_ready_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (wires : Slice program.Wire) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.audit.Plan.all_ready_loop.body self wires
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::all_ready]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.all_ready
  (self : program.Plan) (wires : Slice program.Wire) (first : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len wires
  program.audit.Plan.all_ready_loop { start := 0#usize, «end» := i } self wires
    first

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::reads]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Plan.reads_loop.body
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let s ← lift (Array.to_slice (Array.make 2#usize [ w, w1 ]))
    let out1 ←
      alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone out s
    ok (cont (iter1, out1))

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::reads]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Plan.reads_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Wire)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, out1) => program.audit.Plan.reads_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::reads]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.reads
  (self : program.Plan) (number : Std.Usize) (out : alloc.vec.Vec program.Wire)
  :
  Result (alloc.vec.Vec program.Wire)
  := do
  let line ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      self.lines number
  let i := alloc.vec.Vec.len line.form.products
  let out1 ←
    program.audit.Plan.reads_loop { start := 0#usize, «end» := i } out
      line.form.products
  let out2 ←
    match line.dot with
    | none => ok out1
    | some d =>
      do
      let s ←
        lift (Array.to_slice
          (Array.make 2#usize [ d.left.wire, d.right.wire ]))
      alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone out1 s
  let out3 ← program.audit.push_if out2 line.form.linear
  let out4 ← program.audit.push_if out3 line.wire
  let s := alloc.vec.Vec.deref line.parts
  alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone out4 s

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::stands_at]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.stands_at
  (self : program.Plan) (number : Std.Usize) : Result Std.Usize := do
  let line ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      self.lines number
  let first ←
    match line.wire with
    | none =>
      match line.public with
      | none => ok core.num.Usize.MAX
      | some p => program.Plan.ready_public self p
    | some w => program.Plan.ready self w
  let wires ←
    program.audit.Plan.reads self number (alloc.vec.Vec.new program.Wire)
  let s := alloc.vec.Vec.deref wires
  program.audit.Plan.all_ready self s first

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::starred]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.starred
  (self : program.Plan) (number : Std.Usize) : Result Bool := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      self.lines number
  ok (core.option.Option.is_some l.form.star)

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::under]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Plan.under_loop.body
  (tally : Std.Usize) (v : alloc.vec.Vec program.firm.Tallied)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Tallied) v tally
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Test) t1.tests t
    let s := alloc.vec.Vec.deref t2.small
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize out s
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Tallied) v tally
    let t4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Test) t3.tests t
    let s1 := alloc.vec.Vec.deref t4.whole
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize out1 s1
    ok (cont (iter1, out2))

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::under]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Plan.under_loop
  (iter : core.ops.range.Range Std.Usize) (tally : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (v : alloc.vec.Vec program.firm.Tallied) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.audit.Plan.under_loop.body tally v iter1
      out1)
    (iter, out)

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::under]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.under
  (self : program.Plan) (tally : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  match self.firm with
  | none => ok (alloc.vec.Vec.new Std.Usize)
  | some firm1 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Tallied) firm1.tallies tally
    let i := alloc.vec.Vec.len t.tests
    program.audit.Plan.under_loop { start := 0#usize, «end» := i } tally
      (alloc.vec.Vec.new Std.Usize) firm1.tallies

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::open_lines]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Plan.open_lines_loop.body
  (self : program.Plan) (done1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let s ← program.firm.Plan.tallies self
    let t ← Slice.index_usize s c
    if t.commit < done1
    then
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let v ← program.audit.Plan.under self c
      let s2 := alloc.vec.Vec.deref v
      let s3 ← program.audit.cover s1 s2
      let out1 := deref_mut_back s3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::open_lines]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Plan.open_lines_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  (done1 : Std.Usize) (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => program.audit.Plan.open_lines_loop.body self done1
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::open_lines]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.open_lines
  (self : program.Plan) (count : Std.Usize) (done1 : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneBool true count
  let s ← program.firm.Plan.tallies self
  let i := Slice.len s
  program.audit.Plan.open_lines_loop { start := 0#usize, «end» := i } self
    done1 out

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::standing]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Plan.standing_loop.body
  (self : program.Plan) («open» : Slice Bool) (done1 : Std.Usize)
  (attempt : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize «open» i
    if b
    then
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Line) self.lines i
      if l.name = attempt
      then
        let i1 ← program.audit.Plan.stands_at self i
        if i1 <= done1
        then let out1 ← alloc.vec.Vec.push out i
             ok (cont (iter1, out1))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::standing]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Plan.standing_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Plan)
  («open» : Slice Bool) (done1 : Std.Usize) (attempt : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.audit.Plan.standing_loop.body self «open»
      done1 attempt iter1 out1)
    (iter, out)

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::standing]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.standing
  (self : program.Plan) («open» : Slice Bool) (done1 : Std.Usize)
  (attempt : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len «open»
  program.audit.Plan.standing_loop { start := 0#usize, «end» := i } self «open»
    done1 attempt (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::audited]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.audited
  (self : program.Plan) (done1 : Std.Usize) (attempt : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.lines
  let v ← program.audit.Plan.open_lines self i done1
  let s := alloc.vec.Vec.deref v
  program.audit.Plan.standing self s done1 attempt

/-- [seed_engine::program::audit::{seed_engine::program::Plan}::commit]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Plan.commit
  (self : program.Plan) (check1 : program.Check) : Result Std.Usize := do
  let s ← program.firm.Plan.tallies self
  let t ← Slice.index_usize s check1
  ok t.commit

end seed_engine
