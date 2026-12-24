-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineProgram.Types
import Rust.SeedEngineProgram.Models
import Rust.SeedEngineProgram.Funs.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_wire]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Program.copy_wire_loop.body
  (self : program.Program) («from» : program.Plan) (w : program.Wire)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (program.Wire ×
    program.Program × (alloc.vec.Vec (program.Wire × program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        «from».nodes w
    let (out, self1) ←
      program.Program.node self node.ring node.count 0#usize 0#u32
        program.Op.Given
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Node) self1.plan.nodes out
    let v1 ← alloc.vec.Vec.push v (w, out)
    let v2 := index_mut_back { n with slot := node.slot }
    ok (done (out, { self1 with plan := { self1.plan with nodes := v2 } }, v1))
  | some i =>
    let (w1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq w1 w
    if b
    then
      let (_, w2) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (program.Wire × program.Wire)) v i
      ok (done (w2, self, v))
    else ok (cont iter1)

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_wire]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Program.copy_wire_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  («from» : program.Plan) (w : program.Wire)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (program.Wire × program.Program × (alloc.vec.Vec (program.Wire ×
    program.Wire)))
  := do
  loop
    (fun iter1 => program.audit.Program.copy_wire_loop.body self «from» w v
      iter1)
    iter

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_wire]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Program.copy_wire
  (self : program.Program) («from» : program.Plan) (w : program.Wire)
  (taken : program.audit.Taken) :
  Result (program.Wire × program.Program × program.audit.Taken)
  := do
  let i := alloc.vec.Vec.len taken.wires
  let (w1, self1, v) ←
    program.audit.Program.copy_wire_loop { start := 0#usize, «end» := i } self
      «from» w taken.wires
  ok (w1, self1, { taken with wires := v })

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_some]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Program.copy_some
  (self : program.Program) («from» : program.Plan) (w : Option program.Wire)
  (taken : program.audit.Taken) :
  Result ((Option program.Wire) × program.Program × program.audit.Taken)
  := do
  match w with
  | none => ok (none, self, taken)
  | some w1 =>
    let (w2, self1, taken1) ←
      program.audit.Program.copy_wire self «from» w1 taken
    ok (some w2, self1, taken1)

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_products]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Program.copy_products_loop.body
  («from» : program.Plan) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (products : Slice (program.Wire × program.Wire))
  (taken : program.audit.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (Slice (program.Wire × program.Wire)) × program.audit.Taken)
    (program.Program × (Slice (program.Wire × program.Wire)) ×
    program.audit.Taken))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, products, taken))
  | some t =>
    let (w, w1) ← Slice.index_usize products t
    let (w2, self1, taken1) ←
      program.audit.Program.copy_wire self «from» w taken
    let (w3, self2, taken2) ←
      program.audit.Program.copy_wire self1 «from» w1 taken1
    let s ← Slice.update products t (w2, w3)
    ok (cont (iter1, self2, s, taken2))

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_products]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Program.copy_products_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  («from» : program.Plan) (products : Slice (program.Wire × program.Wire))
  (taken : program.audit.Taken) :
  Result (program.Program × (Slice (program.Wire × program.Wire)) ×
    program.audit.Taken)
  := do
  loop
    (fun (iter1, self1, products1, taken1) =>
      program.audit.Program.copy_products_loop.body «from» iter1 self1
      products1 taken1)
    (iter, self, products, taken)

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_products]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Program.copy_products
  (self : program.Program) («from» : program.Plan)
  (products : Slice (program.Wire × program.Wire))
  (taken : program.audit.Taken) :
  Result (program.Program × (Slice (program.Wire × program.Wire)) ×
    program.audit.Taken)
  := do
  let i := Slice.len products
  program.audit.Program.copy_products_loop { start := 0#usize, «end» := i }
    self «from» products taken

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_dot]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Program.copy_dot
  (self : program.Program) («from» : program.Plan) (dot : Option program.Dot)
  (taken : program.audit.Taken) :
  Result (program.Program × (Option program.Dot) × program.audit.Taken)
  := do
  match dot with
  | none => ok (self, none, taken)
  | some dot1 =>
    let (w, self1, taken1) ←
      program.audit.Program.copy_wire self «from» dot1.left.wire taken
    let (w1, self2, taken2) ←
      program.audit.Program.copy_wire self1 «from» dot1.right.wire taken1
    ok (self2, some
      {
        dot1
          with
          left := { dot1.left with wire := w },
          right := { dot1.right with wire := w1 }
      }, taken2)

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_parts]: loop body 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.audit.Program.copy_parts_loop.body
  («from» : program.Plan) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (parts : Slice program.Wire)
  (taken : program.audit.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (Slice program.Wire) × program.audit.Taken) (program.Program × (Slice
    program.Wire) × program.audit.Taken))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parts, taken))
  | some k1 =>
    let w ← Slice.index_usize parts k1
    let (w1, self1, taken1) ←
      program.audit.Program.copy_wire self «from» w taken
    let s ← Slice.update parts k1 w1
    ok (cont (iter1, self1, s, taken1))

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_parts]: loop 0:
    Source: 'seed-engine/src/program/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.program.audit.Program.copy_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  («from» : program.Plan) (parts : Slice program.Wire)
  (taken : program.audit.Taken) :
  Result (program.Program × (Slice program.Wire) × program.audit.Taken)
  := do
  loop
    (fun (iter1, self1, parts1, taken1) =>
      program.audit.Program.copy_parts_loop.body «from» iter1 self1 parts1
      taken1)
    (iter, self, parts, taken)

/-- [seed_engine::program::audit::{seed_engine::program::Program}::copy_parts]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Program.copy_parts
  (self : program.Program) («from» : program.Plan) (parts : Slice program.Wire)
  (taken : program.audit.Taken) :
  Result (program.Program × (Slice program.Wire) × program.audit.Taken)
  := do
  let i := Slice.len parts
  program.audit.Program.copy_parts_loop { start := 0#usize, «end» := i } self
    «from» parts taken

/-- [seed_engine::program::audit::{seed_engine::program::Program}::import]:
    Source: 'seed-engine/src/program/audit.rs' -/
def _root_.seed_engine.program.audit.Program.import
  (self : program.Program) («from» : program.Plan) (number : Std.Usize)
  (taken : program.audit.Taken) :
  Result (program.Program × program.audit.Taken)
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      «from».lines number
  let line ← program.Line.Insts.CoreCloneClone.clone l
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut line.form.products)
  let (self1, s1, taken1) ←
    program.audit.Program.copy_products self «from» s taken
  let (o, self2, taken2) ←
    program.audit.Program.copy_some self1 «from» line.form.linear taken1
  let (o1, self3, taken3) ←
    program.audit.Program.copy_some self2 «from» line.wire taken2
  let (self4, o2, taken4) ←
    program.audit.Program.copy_dot self3 «from» line.dot taken3
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut line.parts)
  let (self5, s3, taken5) ←
    program.audit.Program.copy_parts self4 «from» s2 taken4
  let (self6, taken6, v, o3, v1) ←
    match line.public with
    | none =>
      let v2 := deref_mut_back1 s3
      let v3 := deref_mut_back s1
      ok (self5, taken5, v3, none, v2)
    | some p =>
      do
      let (copy, self7) ←
        program.Program.shown self5 line.ring line.count 0#usize true
      let v2 ← alloc.vec.Vec.push taken5.publics (p, copy)
      let v3 := deref_mut_back1 s3
      let v4 := deref_mut_back s1
      ok (self7, { taken5 with publics := v2 }, v4, some copy, v3)
  let v2 ←
    alloc.vec.Vec.push self6.plan.lines
      {
        line
          with
          form := { line.form with products := v, linear := o },
          wire := o1,
          «public» := o3,
          dot := o2,
          parts := v1
      }
  ok ({ self6 with plan := { self6.plan with lines := v2 } }, taken6)

end seed_engine
