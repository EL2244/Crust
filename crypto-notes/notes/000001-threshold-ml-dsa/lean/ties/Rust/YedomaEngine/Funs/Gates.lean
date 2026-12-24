-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.CountOnes
import Rust.YedomaEngine.Funs.SeedEngineSrcProgram
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::gates::{yedoma::gates::Builder}::turn_to]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.turn_to
  (self : gates.Builder) (slot : Std.Usize) : Result gates.Builder := do
  let p ← seed_engine.program.Program.turn_to self.program slot
  ok { self with program := p, slot }

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::count]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.count
  (self : gates.Builder) (a : seed_engine.program.Wire) :
  Result Std.Usize
  := do
  seed_engine.program.Program.count self.program a

/-- [yedoma::gates::{yedoma::gates::Builder}::panel]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.panel
  (self : gates.Builder) : Result (Std.U32 × gates.Builder) := do
  let i ← self.turn + self.narrow
  let i1 ← i - self.narrow
  let i2 ← profile.panel self.preparers i1 self.narrow
  ok (i2, { self with turn := i })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::open]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.open
  (self : gates.Builder) (a : seed_engine.program.Wire) (after : Std.Usize) :
  Result (seed_engine.program.Public × gates.Builder)
  := do
  let (panel, self1) ← gates.Builder.panel self
  let panel1 ←
    if self1.guards != 0#u32
    then
      do
      let i ← gates.Builder.Insts.YedomaGatesGatesWirePublic.count self1 a
      let i1 ← 64#usize * self1.narrow
      let i2 ← i1 * self1.narrow
      if i <= i2
      then ok self1.guards
      else ok panel
    else ok panel
  let f ← seed_engine.program.Form.impl.linear a
  let (p, p1) ← seed_engine.program.Program.open self1.program f panel1 after
  ok (p, { self1 with program := p1 })

/-- [yedoma::gates::view]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.view
  (side : gates.Side seed_engine.program.Wire) :
  Result seed_engine.program.View
  := do
  ok
    {
      wire := side.wire,
      start := side.start,
      row := side.row,
      step := side.step
    }

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::dot]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.dot
  (self : gates.Builder) (left : gates.Side seed_engine.program.Wire)
  (right : gates.Side seed_engine.program.Wire) (s : gates.Sizes) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let v ← gates.view left
  let v1 ← gates.view right
  let (w, p) ←
    seed_engine.program.Program.keep_dot self.program
      {
        left := v,
        right := v1,
        outer := s.outer,
        rows := s.rows,
        cols := s.cols,
        inner := s.inner
      } self.preparers 0#usize
  ok (w, { self with program := p })

/-- [yedoma::gates::{yedoma::gates::Builder}::keep_run]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.keep_run
  (self : gates.Builder) (form : seed_engine.program.Form) (s : Std.Usize) :
  Result ((seed_engine.program.Wire × seed_engine.program.Wire) ×
    gates.Builder)
  := do
  if s = self.slot
  then
    let (kept, p) ←
      seed_engine.program.Program.keep self.program form self.preparers 0#usize
    ok ((kept, kept), { self with program := p })
  else
    if s >= self.slots
    then
      let (kept, p) ←
        seed_engine.program.Program.keep self.program form self.preparers
          0#usize
      ok ((kept, kept), { self with program := p })
    else
      let i ← 1#u32 <<< s
      let (both, p) ←
        seed_engine.program.Program.keep_in self.program form self.preparers
          0#usize i
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Wire) both 0#usize
      let i1 := alloc.vec.Vec.len both
      let i2 ← i1 - 1#usize
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Wire) both i2
      ok ((w, w1), { self with program := p })

/-- [yedoma::gates::{yedoma::gates::Builder}::cut]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.cut
  (self : gates.Builder) (a : seed_engine.program.Wire)
  (p : (Std.Usize × Std.Usize)) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let («from», len) := p
  let i ← seed_engine.program.Program.count self.program a
  if len = i
  then ok (a, self)
  else
    let s ← lift (Array.to_slice (Array.make 1#usize [ (a, «from», len) ]))
    let (a1, p1) ← seed_engine.program.Program.concat self.program s
    ok (a1, { self with program := p1 })

/-- [yedoma::gates::{yedoma::gates::Builder}::cut_form]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.Builder.cut_form_loop.body
  (products : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (run : (Std.Usize × Std.Usize)) (iter : core.ops.range.Range Std.Usize)
  (self : gates.Builder)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)))
    (gates.Builder × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, v))
  | some i =>
    let (w, _) ← Slice.index_usize products i
    let (left, self1) ← gates.Builder.cut self w run
    let (_, w1) ← Slice.index_usize products i
    let (right, self2) ← gates.Builder.cut self1 w1 run
    let v1 ← alloc.vec.Vec.push v (left, right)
    ok (cont (iter1, self2, v1))

/-- [yedoma::gates::{yedoma::gates::Builder}::cut_form]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.Builder.cut_form_loop
  (iter : core.ops.range.Range Std.Usize) (self : gates.Builder)
  (products : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (run : (Std.Usize × Std.Usize))
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)) :
  Result (gates.Builder × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, self1, v1) => gates.Builder.cut_form_loop.body products run
      iter1 self1 v1)
    (iter, self, v)

/-- [yedoma::gates::{yedoma::gates::Builder}::cut_form]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.cut_form
  (self : gates.Builder)
  (products : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (linear : Option seed_engine.program.Wire) (run : (Std.Usize × Std.Usize)) :
  Result (seed_engine.program.Form × gates.Builder)
  := do
  let i := Slice.len products
  let (self1, v) ←
    gates.Builder.cut_form_loop { start := 0#usize, «end» := i } self products
      run (alloc.vec.Vec.new (seed_engine.program.Wire ×
      seed_engine.program.Wire))
  match linear with
  | none => ok ({ products := v, linear := none, star := none }, self1)
  | some a =>
    let (w, self2) ← gates.Builder.cut self1 a run
    ok ({ products := v, linear := (some w), star := none }, self2)

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::keep_top]: loop body 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop_body]
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top_loop.body
  (products : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Wire)) (linear : Option seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (i : Std.U32) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (i3 : Std.Usize) (i4 : Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) (i5 : Std.U32)
  (here : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (there : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × Std.U32 × Std.Usize × Std.Usize ×
    (alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32))) ×
    Std.Usize × Std.Usize × (alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) × Std.U32 ×
    (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec seed_engine.program.Wire)) (seed_engine.program.Program ×
    Std.U32 × Std.Usize × Std.Usize × (alloc.vec.Vec (seed_engine.program.Picks
    × (alloc.vec.Vec Std.U32))) × Std.Usize × Std.Usize × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)) × Std.U32 × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)) × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, i, i1, i2, v, i3, i4, v1, v2, i5, here, there))
  | some s =>
    let run ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v1 s
    let s1 := alloc.vec.Vec.deref products
    let (form, self) ←
      gates.Builder.cut_form
        {
          program := p,
          preparers := i,
          narrow := i1,
          turn := i2,
          lists := v,
          slot := i3,
          slots := i4,
          runs := v1,
          tops := v2,
          guards := i5
        } s1 linear run
    let ((first, last), self1) ← gates.Builder.keep_run self form s
    let (_, i6) := run
    let here1 ← alloc.vec.Vec.push here (first, 0#usize, i6)
    let there1 ← alloc.vec.Vec.push there last
    let p1 ← seed_engine.program.Program.output self1.program last
    ok (cont (iter1, p1, self1.preparers, self1.narrow, self1.turn,
      self1.lists, self1.slot, self1.slots, self1.runs, self1.tops,
      self1.guards, here1, there1))

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::keep_top]: loop 0:
    Source: 'yedoma/src/gates.rs' -/
@[rust_loop]
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top_loop
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (i : Std.U32) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (i3 : Std.Usize) (i4 : Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) (i5 : Std.U32)
  (products : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Wire)) (linear : Option seed_engine.program.Wire)
  (here : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (there : alloc.vec.Vec seed_engine.program.Wire) :
  Result (seed_engine.program.Program × Std.U32 × Std.Usize × Std.Usize ×
    (alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32))) ×
    Std.Usize × Std.Usize × (alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) × Std.U32 ×
    (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, p1, i6, i7, i8, v3, i9, i10, v4, v5, i11, here1, there1) =>
      gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top_loop.body
      products linear iter1 p1 i6 i7 i8 v3 i9 i10 v4 v5 i11 here1 there1)
    (iter, p, i, i1, i2, v, i3, i4, v1, v2, i5, here, there)

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::keep_top]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top
  (self : gates.Builder)
  (products : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Wire)) (linear : Option seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let i := alloc.vec.Vec.len self.runs
  let (p, i1, i2, i3, v, i4, i5, v1, v2, i6, here, there) ←
    gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top_loop
      { start := 0#usize, «end» := i } self.program self.preparers self.narrow
      self.turn self.lists self.slot self.slots self.runs self.tops self.guards
      products linear (alloc.vec.Vec.new (seed_engine.program.Wire × Std.Usize
      × Std.Usize)) (alloc.vec.Vec.new seed_engine.program.Wire)
  let v3 ← alloc.vec.Vec.push v2 there
  let i7 := alloc.vec.Vec.len here
  if i7 = 1#usize
  then
    let (w, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × Std.Usize × Std.Usize)) here 0#usize
    ok (w,
      {
        program := p,
        preparers := i1,
        narrow := i2,
        turn := i3,
        lists := v,
        slot := i4,
        slots := i5,
        runs := v1,
        tops := v3,
        guards := i6
      })
  else
    let s := alloc.vec.Vec.deref here
    let (w, p1) ← seed_engine.program.Program.concat p s
    ok (w,
      {
        program := p1,
        preparers := i1,
        narrow := i2,
        turn := i3,
        lists := v,
        slot := i4,
        slots := i5,
        runs := v1,
        tops := v3,
        guards := i6
      })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::keep]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.keep
  (self : gates.Builder)
  (products : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Wire)) (linear : Option seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let (w, p) ←
    seed_engine.program.Program.keep self.program
      { products, linear, star := none } self.preparers 0#usize
  ok (w, { self with program := p })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::concat]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.concat
  (self : gates.Builder)
  (parts : Slice (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.concat self.program parts
  ok (w, { self with program := p })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::zeros]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.zeros
  (self : gates.Builder) (count1 : Std.Usize) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.zeros self.program count1
  ok (w, { self with program := p })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::and]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.and
  (self : gates.Builder) (a : seed_engine.program.Wire)
  (p : seed_engine.program.Public) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let (w, p1) ← seed_engine.program.Program.and self.program a p
  ok (w, { self with program := p1 })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::not]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.not
  (self : gates.Builder) (a : seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.not self.program a
  ok (w, { self with program := p })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::xor]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.xor
  (self : gates.Builder) (a : seed_engine.program.Wire)
  (b : seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.xor self.program a b
  ok (w, { self with program := p })

/-- [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}::ready]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic.ready
  (self : gates.Builder) (a : seed_engine.program.Wire) :
  Result Std.Usize
  := do
  seed_engine.program.Program.ready self.program a

/-- Trait implementation: [yedoma::gates::{impl yedoma::gates::Gates<seed_engine::program::Wire, seed_engine::program::Public> for yedoma::gates::Builder}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Builder.Insts.YedomaGatesGatesWirePublic : gates.Gates gates.Builder
  seed_engine.program.Wire seed_engine.program.Public := {
  coremarkerCopyInst := seed_engine.program.Wire.Insts.CoreMarkerCopy
  count := gates.Builder.Insts.YedomaGatesGatesWirePublic.count
  ready := gates.Builder.Insts.YedomaGatesGatesWirePublic.ready
  xor := gates.Builder.Insts.YedomaGatesGatesWirePublic.xor
  not := gates.Builder.Insts.YedomaGatesGatesWirePublic.not
  and := gates.Builder.Insts.YedomaGatesGatesWirePublic.and
  zeros := gates.Builder.Insts.YedomaGatesGatesWirePublic.zeros
  concat := gates.Builder.Insts.YedomaGatesGatesWirePublic.concat
  keep := gates.Builder.Insts.YedomaGatesGatesWirePublic.keep
  keep_top := gates.Builder.Insts.YedomaGatesGatesWirePublic.keep_top
  dot := gates.Builder.Insts.YedomaGatesGatesWirePublic.dot
  «open» := gates.Builder.Insts.YedomaGatesGatesWirePublic.open
}

/-- [yedoma::gates::{yedoma::gates::Builder}::fixed]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.fixed
  (self : gates.Builder) (lanes : alloc.vec.Vec Std.U32) :
  Result (seed_engine.program.Picks × gates.Builder)
  := do
  let i := alloc.vec.Vec.len lanes
  let (out, p) ← seed_engine.program.Program.picks self.program i 0#usize
  let v ← alloc.vec.Vec.push self.lists (out, lanes)
  ok (out, { self with program := p, lists := v })

/-- [yedoma::gates::{yedoma::gates::Builder}::new]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Builder.new
  (terms : seed_engine.keys.Terms) (parties : seed_engine.program.Parties) :
  Result gates.Builder
  := do
  let program ← seed_engine.program.Program.new terms parties
  let narrow ←
    if terms.slots > 1#usize
    then
      do
      let i ← core.num.U32.count_ones parties.preparers
      ok (UScalar.cast .Usize i)
    else terms.f + 1#usize
  let program1 ← seed_engine.program.Program.follow program
  ok
    {
      program := program1,
      preparers := parties.preparers,
      narrow,
      turn := 0#usize,
      lists :=
        (alloc.vec.Vec.new
          (seed_engine.program.Picks
          ×
          (alloc.vec.Vec
          Std.U32))),
      slot := 0#usize,
      slots := terms.slots,
      runs := (alloc.vec.Vec.new (Std.Usize × Std.Usize)),
      tops := (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire)),
      guards := 0#u32
    }

/-- [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Side<W>}::clone]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Side.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : gates.Side W) :
  Result (gates.Side W)
  := do
  let t ← corecloneCloneInst.clone self.wire
  let i ← lift (core.clone.impls.CloneIsize.clone self.start)
  let i1 ← lift (core.clone.impls.CloneIsize.clone self.row)
  let i2 ← lift (core.clone.impls.CloneIsize.clone self.step)
  ok { wire := t, start := i, row := i1, step := i2 }

/-- Trait implementation: [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Side<W>}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Side.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (gates.Side W) := {
  clone := gates.Side.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [yedoma::gates::{impl core::marker::Copy for yedoma::gates::Side<W>}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Side.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (gates.Side W) := {
  cloneInst := gates.Side.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Sizes}::clone]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Sizes.Insts.CoreCloneClone.clone
  (self : gates.Sizes) : Result gates.Sizes := do
  ok self

/-- Trait implementation: [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Sizes}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Sizes.Insts.CoreCloneClone : core.clone.Clone gates.Sizes := {
  clone := gates.Sizes.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::gates::{impl core::marker::Copy for yedoma::gates::Sizes}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Sizes.Insts.CoreMarkerCopy : core.marker.Copy gates.Sizes := {
  cloneInst := gates.Sizes.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::gates::{impl core::marker::Copy for yedoma::gates::Bit<W>}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Bit.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (gates.Bit W) := {
  cloneInst := gates.Bit.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Top}::clone]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Top.Insts.CoreCloneClone.clone
  (self : gates.Top) : Result gates.Top := do
  ok self

/-- Trait implementation: [yedoma::gates::{impl core::clone::Clone for yedoma::gates::Top}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Top.Insts.CoreCloneClone : core.clone.Clone gates.Top := {
  clone := gates.Top.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::gates::{impl core::marker::Copy for yedoma::gates::Top}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Top.Insts.CoreMarkerCopy : core.marker.Copy gates.Top := {
  cloneInst := gates.Top.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::gates::{impl core::marker::StructuralPartialEq for yedoma::gates::Top}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Top.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq gates.Top := {
}

/-- [yedoma::gates::{impl core::cmp::Eq for yedoma::gates::Top}::assert_fields_are_eq]:
    Source: 'yedoma/src/gates.rs' -/
def _root_.yedoma.gates.Top.Insts.CoreCmpEq.assert_fields_are_eq
  (self : gates.Top) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::gates::{impl core::cmp::Eq for yedoma::gates::Top}]
    Source: 'yedoma/src/gates.rs' -/
@[reducible]
def _root_.yedoma.gates.Top.Insts.CoreCmpEq : core.cmp.Eq gates.Top := {
  partialEqInst := gates.Top.Insts.CoreCmpPartialEqTop
  assert_fields_are_eq := gates.Top.Insts.CoreCmpEq.assert_fields_are_eq
}

end yedoma
