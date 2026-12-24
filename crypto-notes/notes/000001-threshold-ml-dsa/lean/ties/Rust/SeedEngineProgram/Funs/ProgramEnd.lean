-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineProgram.Types
import Rust.SeedEngineProgram.Models
import Rust.SeedEngineProgram.Funs.Program
import Rust.SeedEngineProgram.Funs.ProgramFirm
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::runs::{seed_engine::program::Program}::tally]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.tally_loop.body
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
  (i3 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool) (upto : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : program.runs.Growth)
  (among : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.runs.Growth ×
    (alloc.vec.Vec Std.Usize)) ((Std.Usize × Std.Usize) × program.runs.Growth ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (p1, g, among))
  | some i4 =>
    let b6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        g.covered i4
    if b6
    then ok (cont (iter1, g, among))
    else
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Line) v3 i4
      let (i5, _) := p1
      if l.name = i5
      then
        let s ← lift (Array.to_slice (Array.make 1#usize [ i4 ]))
        let i6 ←
          program.runs.Program.stands
            {
              plan :=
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
                },
              slot := i3,
              follows := b2,
              packs := b3,
              «name» := p1,
              growth := g,
              wide := o3,
              hides := b4,
              refused := b5
            } s
        if i6 <= upto
        then
          let among1 ← alloc.vec.Vec.push among i4
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Bool) g.covered i4
          let v11 := index_mut_back true
          ok (cont (iter1, { g with covered := v11 }, among1))
        else ok (cont (iter1, g, among))
      else ok (cont (iter1, g, among))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::tally]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.tally_loop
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
  (i3 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (upto : Std.Usize) (among : alloc.vec.Vec Std.Usize) :
  Result ((Std.Usize × Std.Usize) × program.runs.Growth × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, g1, among1) => program.runs.Program.tally_loop.body t p v v1
      v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 i3 b2 b3 p1 o3 b4 b5
      upto iter1 g1 among1)
    (iter, g, among)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::tally]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.tally
  (self : program.Program) (upto : Std.Usize) (after : Std.Usize) :
  Result (program.Check × program.Program)
  := do
  let self1 ← program.runs.Program.settle self
  let i := alloc.vec.Vec.len self1.plan.lines
  let (p, g, among) ←
    program.runs.Program.tally_loop { start := 0#usize, «end» := i }
      self1.plan.terms self1.plan.parties self1.plan.nodes self1.plan.steps
      self1.plan.publics self1.plan.lines self1.plan.regions self1.plan.ties
      self1.plan.numbers self1.plan.factors self1.plan.factors_ready
      self1.plan.own_wires self1.plan.link self1.plan.weighed self1.plan.folds
      self1.plan.run self1.plan.checks self1.plan.covered self1.plan.rounds
      self1.plan.firm self1.plan.seals self1.slot self1.follows self1.packs
      self1.name self1.growth self1.wide self1.hides self1.refused upto
      (alloc.vec.Vec.new Std.Usize)
  if self1.plan.run
  then
    let b ← program.firm.Plan.is_audit self1.plan
    if b
    then
      let s ← program.firm.Plan.tallies self1.plan
      let b1 ← core.slice.Slice.is_empty s
      let self2 ←
        program.Program.need { self1 with «name» := p, growth := g } b1
      let s1 := alloc.vec.Vec.deref among
      program.firm.Program.tallied self2 s1 after
    else
      let self2 ←
        program.Program.need { self1 with «name» := p, growth := g } true
      let s := alloc.vec.Vec.deref among
      program.firm.Program.tallied self2 s after
  else
    let self2 ←
      program.Program.need { self1 with «name» := p, growth := g } false
    let s := alloc.vec.Vec.deref among
    program.firm.Program.tallied self2 s after

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.finish_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some m =>
    let m1 ← Array.index_usize program.MODULI m
    let (b, _) ← program.Plan.linked self.plan m1.check
    let b1 ← program.Plan.deals self.plan core.num.U32.MAX m
    let self1 ← program.Program.need self (b = b1)
    ok (cont (iter1, self1))

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.finish_loop0.body iter1 self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.finish_loop1.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (weighed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weighed)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let b : Bool ←
      match s.kind with
      | program.Kind.Input _ => ok false
      | program.Kind.Note _ => ok false
      | program.Kind.Kept => ok false
      | program.Kind.Open => ok false
      | program.Kind.Loose _ => ok true
      | program.Kind.Sum => ok false
      | program.Kind.Cut _ => ok false
    if b
    then ok (cont (iter1, weighed))
    else
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) v i
      let weighed1 ← program.larger weighed s1.round
      ok (cont (iter1, weighed1))

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (weighed : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, weighed1) => program.Program.finish_loop1.body v iter1
      weighed1)
    (iter, weighed)

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop body 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.finish_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (weighed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize) (program.Program × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, weighed))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i
    let form ← program.Form.Insts.CoreCloneClone.clone l.form
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i
    let i1 ← lift (core.option.Option.unwrap_or l1.slot 0#usize)
    let l2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i
    let b := core.option.Option.is_none l2.dot
    if b
    then
      let ((_, _, i2), self1) ←
        program.Program.shape { self with slot := i1 } form
      let weighed1 ← program.larger weighed i2
      ok (cont (iter1, self1, weighed1))
    else ok (cont (iter1, { self with slot := i1 }, weighed))

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.finish_loop2
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (weighed : Std.Usize) :
  Result (program.Program × Std.Usize)
  := do
  loop
    (fun (iter1, self1, weighed1) => program.Program.finish_loop2.body iter1
      self1 weighed1)
    (iter, self, weighed)

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop body 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.finish_loop3.body
  (v : alloc.vec.Vec program.Line) (iter : core.ops.range.Range Std.Usize)
  (wide : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v i
    match l.ring with
    | program.Ring.Bit => ok (cont (iter1, wide))
    | program.Ring.Residue => ok (cont (iter1, wide))
    | program.Ring.K => ok (cont (iter1, wide))
    | program.Ring.F => ok (cont (iter1, wide))
    | program.Ring.Z n =>
      if n > 17#usize
      then ok (cont (iter1, 41#usize))
      else ok (cont (iter1, wide))
    | program.Ring.L _ => ok (cont (iter1, wide))
    | program.Ring.P => ok (cont (iter1, wide))
    | program.Ring.Six => ok (cont (iter1, wide))
    | program.Ring.Short => ok (cont (iter1, wide))
    | program.Ring.P26 => ok (cont (iter1, wide))
    | program.Ring.Large => ok (cont (iter1, wide))
    | program.Ring.Large6 => ok (cont (iter1, wide))

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.finish_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Line)
  (wide : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, wide1) => program.Program.finish_loop3.body v iter1 wide1)
    (iter, wide)

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop body 5:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.finish_loop4_loop0.body
  (round : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)))
  := do
  let i := alloc.vec.Vec.len v
  if i < round
  then let v1 ← alloc.vec.Vec.push v (alloc.vec.Vec.new Std.Usize)
       ok (cont v1)
  else ok (done v)

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop 5:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.finish_loop4_loop0
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (round : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun v1 => program.Program.finish_loop4_loop0.body round v1)
    v

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop body 4:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.finish_loop4.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let v2 ← program.Program.finish_loop4_loop0 v1 s.round
    let i1 ← s.round - 1#usize
    let (v3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) v2 i1
    let v4 ← alloc.vec.Vec.push v3 i
    let v5 := index_mut_back v4
    ok (cont (iter1, v5))

/-- [seed_engine::program::{seed_engine::program::Program}::finish]: loop 4:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.finish_loop4
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, v2) => program.Program.finish_loop4.body v iter1 v2)
    (iter, v1)

/-- [seed_engine::program::{seed_engine::program::Program}::finish]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.finish
  (self : program.Program) :
  Result (core.result.Result program.Plan Abort)
  := do
  let self1 ←
    program.Program.finish_loop0 { start := 0#usize, «end» := 2#usize } self
  let b ← program.Program.masks_serve_once self1
  let self2 ← program.Program.need self1 ((¬ self1.plan.run) && b)
  let self3 ← program.Program.unmixed self2
  let self4 ← program.Program.fit_loose self3
  let self5 ← program.spread.Program.fit_slots self4
  if self5.refused
  then ok (core.result.Result.Err Abort.Order)
  else
    let i := alloc.vec.Vec.len self5.plan.nodes
    let b1 ← alloc.vec.Vec.is_empty Global self5.plan.ties
    let self6 ←
      if b1
      then
        ok
          {
            self5
              with
              plan := { self5.plan with own_wires := i }, slot := 0#usize
          }
      else
        program.Program.add_link
          {
            self5
              with
              plan := { self5.plan with own_wires := i }, slot := 0#usize
          }
    let i1 := alloc.vec.Vec.len self6.plan.steps
    let weighed ←
      program.Program.finish_loop1 { start := 0#usize, «end» := i1 }
        self6.plan.steps 1#usize
    let i2 := alloc.vec.Vec.len self6.plan.lines
    let (self7, weighed1) ←
      program.Program.finish_loop2 { start := 0#usize, «end» := i2 } self6
        weighed
    let self8 ← program.Program.fit_rounds { self7 with slot := 0#usize }
    let self9 ← program.Program.need self8 (weighed1 < 65535#usize)
    if self9.refused
    then ok (core.result.Result.Err Abort.Order)
    else
      let b2 := core.option.Option.is_some self9.plan.firm
      if b2
      then
        program.firm.Program.finish_firm
          { self9 with plan := { self9.plan with weighed := weighed1 } }
          weighed1
      else
        let i3 := alloc.vec.Vec.len self9.plan.lines
        let wide ←
          program.Program.finish_loop3 { start := 0#usize, «end» := i3 }
            self9.plan.lines 17#usize
        let wide1 ←
          match self9.wide with
          | none => ok wide
          | some named => ok named
        let self10 ←
          program.Program.fit_ring
            { self9 with plan := { self9.plan with weighed := weighed1 } }
            wide1
        if self10.refused
        then ok (core.result.Result.Err Abort.Order)
        else
          let bits ←
            program.Program.lines_of self10 (program.Ring.Bit, program.Ring.K)
              256#usize 0#usize
          let residues ←
            program.Program.lines_of self10 (program.Ring.Residue,
              program.Ring.F) 11#usize 0#usize
          let numbers ←
            program.Program.lines_of self10 (program.Ring.Z wide1,
              program.Ring.L wide1) 256#usize 0#usize
          let primes ←
            program.Program.lines_of self10 (program.Ring.P, program.Ring.Six)
              6#usize 0#usize
          let short ←
            program.Program.lines_of self10 (program.Ring.Short,
              program.Ring.P26) 26#usize 0#usize
          let (_, _, v, _) := bits
          let i4 := alloc.vec.Vec.len v
          let (_, _, v1, _) := residues
          let i5 := alloc.vec.Vec.len v1
          let i6 ← program.larger i4 i5
          let (_, _, v2, _) := numbers
          let i7 := alloc.vec.Vec.len v2
          let (_, _, v3, _) := primes
          let i8 := alloc.vec.Vec.len v3
          let i9 ← program.larger i7 i8
          let most ← program.larger i6 i9
          let large1 ←
            program.Program.lines_of self10 (program.Ring.Large,
              program.Ring.Large6) 1#usize 0#usize
          let (_, _, v4, _) := short
          let i10 := alloc.vec.Vec.len v4
          let (_, _, v5, _) := large1
          let i11 := alloc.vec.Vec.len v5
          let i12 ← program.larger i10 i11
          let most1 ← program.larger most i12
          let numbers1 ←
            program.Program.lines_of self10 (program.Ring.Z wide1,
              program.Ring.L wide1) 256#usize most1
          let i13 ← program.size bits
          let i14 ← program.size residues
          let i15 ← i13 + i14
          let i16 ← program.size numbers1
          let i17 ← i15 + i16
          let i18 ← program.size primes
          let i19 ← i17 + i18
          let i20 ← program.size short
          let i21 ← i19 + i20
          let i22 ← program.size large1
          let checked ← i21 + i22
          let i23 := alloc.vec.Vec.len self10.plan.lines
          let self11 ← program.Program.need self10 (checked = i23)
          let self12 ←
            program.Program.add_check self11 program.Ring.K bits most1
          let self13 ←
            program.Program.add_check self12 program.Ring.F residues most1
          let self14 ←
            program.Program.add_check self13 (program.Ring.L wide1) numbers1
              most1
          let self15 ←
            program.Program.add_check self14 program.Ring.Six primes most1
          let self16 ←
            program.Program.add_check self15 program.Ring.P26 short most1
          let self17 ←
            program.Program.add_check self16 program.Ring.Large6 large1 most1
          let self18 ← program.Program.place_regions self17
          let v6 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneUsize) (alloc.vec.Vec.new Std.Usize) weighed1
          let i24 := alloc.vec.Vec.len self18.plan.steps
          let v7 ←
            program.Program.finish_loop4 { start := 0#usize, «end» := i24 }
              self18.plan.steps v6
          let self19 ←
            program.parts.Program.cut_rounds
              { self18 with plan := { self18.plan with rounds := v7 } }
              weighed1
          let self20 ← program.covering.Program.fit_covering self19
          let i25 := alloc.vec.Vec.len self20.plan.rounds
          let self21 ←
            program.Program.need self20 ((self20.plan.terms.slots = 1#usize) ||
              (i25 < 256#usize))
          let i26 := alloc.vec.Vec.len self21.plan.rounds
          let self22 ← program.Program.need self21 (i26 < 65535#usize)
          if self22.refused
          then ok (core.result.Result.Err Abort.Order)
          else
            let b3 ← alloc.vec.Vec.is_empty Global self22.plan.folds
            if b3
            then ok (core.result.Result.Err Abort.Order)
            else ok (core.result.Result.Ok self22.plan)

end seed_engine
