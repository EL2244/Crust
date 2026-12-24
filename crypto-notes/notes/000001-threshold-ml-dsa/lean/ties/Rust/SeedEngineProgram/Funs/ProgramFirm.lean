-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineProgram.Types
import Rust.SeedEngineProgram.Models
import Rust.SeedEngineProgram.Funs.Program
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.OptionMore
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_among]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.firm_among_loop.body
  (terms1 : keys.Terms) (run1 : Bool) (list : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (narrow : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done narrow)
  | some i =>
    let i1 ← lift (UScalar.cast_fromBool .U32 (run1 || (i <= terms1.f)))
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i
    let i3 ← i1 <<< i2
    let narrow1 ← lift (narrow ||| i3)
    ok (cont (iter1, narrow1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_among]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.firm_among_loop
  (terms1 : keys.Terms) (iter : core.ops.range.Range Std.Usize) (run1 : Bool)
  (list : alloc.vec.Vec Std.Usize) (narrow : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, narrow1) => program.firm.Program.firm_among_loop.body terms1
      run1 list iter1 narrow1)
    (iter, narrow)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_among]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.firm_among
  (terms1 : keys.Terms) (among : Std.U32) (run1 : Bool) :
  Result program.Program
  := do
  let i ← core.num.U32.count_ones among
  let count ← lift (UScalar.cast .Usize i)
  let b ← keys.Terms.valid terms1
  let good : Bool ←
    if b
    then
      do
      let i1 ← 3#usize * terms1.f
      let i2 ← i1 + 1#usize
      if terms1.n = i2
      then
        let i3 ← terms1.f + 1#usize
        if terms1.slots = i3
        then let i4 ← among >>> terms1.n
             ok (i4 = 0#u32)
        else ok false
      else ok false
    else ok false
  let list ← program.members among
  let i1 := alloc.vec.Vec.len list
  let narrow ←
    program.firm.Program.firm_among_loop terms1
      { start := 0#usize, «end» := i1 } run1 list 0#u32
  let i2 ← 3#usize * terms1.f
  let out ←
    program.Program.new terms1
      {
        preparers := among,
        outsiders := 0#u32,
        wide := among,
        narrow,
        folds := (count <= i2)
      }
  let b1 : Bool ←
    if good
    then do
         let i3 ← 2#usize * terms1.f
         ok (count <= i3)
    else ok true
  let i3 ← 2#usize * terms1.f
  let i4 ← lift (core.num.Usize.saturating_sub count i3)
  let i5 ← program.larger i4 1#usize
  let f ← program.firm.Firm.Insts.CoreDefaultDefault.default
  ok
    {
      out
        with
        plan :=
          { out.plan with run := run1, firm := (some { f with span := i5 }) },
        follows := true,
        packs := (¬ run1),
        refused := b1
    }

/-- [seed_engine::program::firm::{seed_engine::program::Program}::extra]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.extra
  (self : program.Program) :
  Result (program.firm.Firm × (program.firm.Firm → program.Program))
  := do
  let b := core.option.Option.is_none self.plan.firm
  let f ← program.firm.Firm.Insts.CoreDefaultDefault.default
  let (f1, get_or_insert_back) ←
    core.option.Option.get_or_insert self.plan.firm f
  let back :=
    fun f2 =>
      let o := get_or_insert_back f2
      {
        self
          with
          plan := { self.plan with firm := o }, refused := (self.refused || b)
      }
  ok (f1, back)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.firm_loop.body
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i
    let ((place, _), out1) ←
      program.Program.noted out i1 program.Ring.Bit program.firm.LOCK 1#usize
    let (f, extra_back) ← program.firm.Program.extra out1
    let v ← alloc.vec.Vec.push f.locks place
    let out2 := extra_back { f with locks := v }
    ok (cont (iter1, out2))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.firm_loop
  (iter : core.ops.range.Range Std.Usize) (out : program.Program)
  (list : alloc.vec.Vec Std.Usize) :
  Result program.Program
  := do
  loop
    (fun (iter1, out1) => program.firm.Program.firm_loop.body list iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.firm
  (terms1 : keys.Terms) (preparers : Std.U32) : Result program.Program := do
  let out ← program.firm.Program.firm_among terms1 preparers false
  let list ← program.members preparers
  let i := alloc.vec.Vec.len list
  program.firm.Program.firm_loop { start := 0#usize, «end» := i } out list

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_run]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.firm_run
  (terms1 : keys.Terms) (online : Std.U32) : Result program.Program := do
  program.firm.Program.firm_among terms1 online true

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_audit]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.firm_audit
  (terms1 : keys.Terms) (online : Std.U32) : Result program.Program := do
  let out ← program.firm.Program.firm_among terms1 online true
  let (f, extra_back) ← program.firm.Program.extra out
  ok (extra_back { f with audit := true })

/-- [seed_engine::program::firm::{seed_engine::program::Program}::append]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.append
  (self : program.Program) (round : Std.Usize) (bytes : Std.Usize) :
  Result program.Program
  := do
  if self.plan.run
  then
    if round > 0#usize
    then
      let self1 ← program.Program.need self (bytes > 0#usize)
      let (f, extra_back) ← program.firm.Program.extra self1
      let b ←
        Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqUsize
          core.cmp.PartialEqUsize f.appended (0#usize, 0#usize)
      let self2 := extra_back f
      let (f1, extra_back1) ←
        program.firm.Program.extra
          { self2 with refused := (self2.refused || b) }
      ok (extra_back1 { f1 with appended := (round, bytes) })
    else
      let self1 ← program.Program.need self false
      let (f, extra_back) ← program.firm.Program.extra self1
      let b ←
        Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqUsize
          core.cmp.PartialEqUsize f.appended (0#usize, 0#usize)
      let self2 := extra_back f
      let (f1, extra_back1) ←
        program.firm.Program.extra
          { self2 with refused := (self2.refused || b) }
      ok (extra_back1 { f1 with appended := (round, bytes) })
  else
    let self1 ← program.Program.need self false
    let (f, extra_back) ← program.firm.Program.extra self1
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqUsize
        core.cmp.PartialEqUsize f.appended (0#usize, 0#usize)
    let self2 := extra_back f
    let (f1, extra_back1) ←
      program.firm.Program.extra { self2 with refused := (self2.refused || b) }
    ok (extra_back1 { f1 with appended := (round, bytes) })

/-- [seed_engine::program::firm::{seed_engine::program::Program}::ring_at]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.ring_at
  (self : program.Program) («at» : Std.Usize) :
  Result (program.Ring × program.Ring × Std.Usize)
  := do
  let bits ← lift (core.option.Option.unwrap_or self.wide 1#usize)
  if «at» < 3#usize
  then Array.index_usize program.runs.RINGS «at»
  else ok (program.Ring.Z bits, program.Ring.L bits, 256#usize)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::source_in]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.source_in
  (self : program.Program) (family1 : program.Family) (ring : program.Ring)
  (count : Std.Usize) (slots : Std.U32) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  let i ← slots >>> self.plan.terms.slots
  let fits : Bool ←
    if i = 0#u32
    then
      do
      let i1 ← program.Program.slot_of self ring
      let i2 ← slots >>> i1
      let i3 ← lift (i2 &&& 1#u32)
      ok (i3 = 0#u32)
    else ok false
  if fits
  then
    let b ← program.firm.Plan.is_firm self.plan
    if b
    then
      match ring with
      | program.Ring.Bit =>
        let self1 ← program.Program.need self true
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.Bit count slots
      | program.Ring.Residue =>
        let self1 ← program.Program.need self true
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.Residue count slots
      | program.Ring.K =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.K count slots
      | program.Ring.F =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.F count slots
      | program.Ring.Z _ =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1 ring count
          slots
      | program.Ring.L _ =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1 ring count
          slots
      | program.Ring.P =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.P count slots
      | program.Ring.Six =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.Six count slots
      | program.Ring.Short =>
        let self1 ← program.Program.need self true
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.Short count slots
      | program.Ring.P26 =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.P26 count slots
      | program.Ring.Large =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.Large count slots
      | program.Ring.Large6 =>
        let self1 ← program.Program.need self false
        program.Program.drawn_in self1 program.Use.Source family1
          program.Ring.Large6 count slots
    else
      let self1 ← program.Program.need self false
      program.Program.drawn_in self1 program.Use.Source family1 ring count
        slots
  else
    let self1 ← program.Program.need self false
    program.Program.drawn_in self1 program.Use.Source family1 ring count 0#u32

/-- [seed_engine::program::firm::{seed_engine::program::Program}::tie_sum]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.tie_sum
  (self : program.Program) (side : program.Wire) (place : program.Place)
  (mu : program.Wire) :
  Result (program.Tie × program.Program)
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes side
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes mu
  let given : Bool ←
    match a.op with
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
  let drawn : Bool ←
    match b.op with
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
  let b1 ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Sum
  let b2 ←
    program.Ring.Insts.CoreCmpPartialEqRing.eq b.ring program.Ring.Residue
  let self1 ←
    program.Program.need self (((((b1 && given) && drawn) && b2) && (((
      a.count = step.count) && (b.count = step.count)) && (b.slot = 0#usize)))
      && (a.ready >= step.round))
  let (tie, self2) ← program.Program.tie self1 side
  let (f, extra_back) ← program.firm.Program.extra self2
  let v ←
    alloc.vec.Vec.push f.summed ({ tie, place := place, mu := mu } :
      program.firm.Summed)
  let self3 := extra_back { f with summed := v }
  ok (tie, self3)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::bare]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.bare
  (self : program.Program) (w : program.Wire) (panel : Std.U32)
  (after : Std.Usize) :
  Result (program.Public × program.Program)
  := do
  if self.plan.run
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Residue
    let self1 ← program.Program.need self b
    let f ← program.Form.impl.linear w
    let i ← rule.OPEN_ROWS
    let ((place, «public»), self2) ←
      program.Program.opened { self1 with packs := false } f panel after i
    let (f1, extra_back) ←
      program.firm.Program.extra { self2 with packs := self.packs }
    let v ← alloc.vec.Vec.push f1.bare place
    let self3 := extra_back { f1 with bare := v }
    ok («public», self3)
  else
    let self1 ← program.Program.need self false
    let f ← program.Form.impl.linear w
    let i ← rule.OPEN_ROWS
    let ((place, «public»), self2) ←
      program.Program.opened { self1 with packs := false } f panel after i
    let (f1, extra_back) ←
      program.firm.Program.extra { self2 with packs := self.packs }
    let v ← alloc.vec.Vec.push f1.bare place
    let self3 := extra_back { f1 with bare := v }
    ok («public», self3)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::reveal]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.reveal
  (self : program.Program) (check1 : program.Check) : Result Std.Usize := do
  match self.plan.firm with
  | none => ok 0#usize
  | some firm1 =>
    let i := alloc.vec.Vec.len firm1.tallies
    if check1 < i
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.firm.Tallied) firm1.tallies check1
      t.commit + 1#usize
    else ok 0#usize

/-- [seed_engine::program::firm::{seed_engine::program::Program}::blind]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.blind_loop.body
  (ring : program.Ring) (slots : Std.U32) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec (Option program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Option program.Wire))) (program.Program × (alloc.vec.Vec
    (Option program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some s =>
    let i ← slots >>> s
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 := alloc.vec.Vec.len self.plan.regions
      let copy ← if i2 > first
                 then ok (some first)
                 else ok none
      let (w, self1) ←
        program.Program.apart self program.Use.Blind ring 1#usize s copy
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          program.Wire)) out s
      let out1 := index_mut_back (some w)
      ok (cont (iter1, self1, out1))
    else ok (cont (iter1, self, out))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::blind]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.blind_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (slots : Std.U32)
  (out : alloc.vec.Vec (Option program.Wire)) (first : Std.Usize) :
  Result (program.Program × (alloc.vec.Vec (Option program.Wire)))
  := do
  loop
    (fun (iter1, self1, out1) => program.firm.Program.blind_loop.body ring
      slots first iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::blind]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.blind
  (self : program.Program) (ring : program.Ring) (slots : Std.U32) :
  Result ((alloc.vec.Vec (Option program.Wire)) × program.Program)
  := do
  let out ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      program.Wire.Insts.CoreCloneClone) none self.plan.terms.slots
  let first := alloc.vec.Vec.len self.plan.regions
  let i ← if slots = 0#u32
          then ok 0#usize
          else ok (alloc.vec.Vec.len out)
  let (self1, out1) ←
    program.firm.Program.blind_loop { start := 0#usize, «end» := i } self ring
      slots out first
  if slots = 0#u32
  then ok (alloc.vec.Vec.new (Option program.Wire), self1)
  else ok (out1, self1)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::line_parts]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.line_parts
  (self : program.Program) (line : program.Line) :
  Result (Std.U32 × Std.U32)
  := do
  let i ← lift (core.option.Option.unwrap_or line.slot 0#usize)
  let own ← 1#u32 <<< i
  let b := core.option.Option.is_some line.dot
  let b1 ← alloc.vec.Vec.is_empty Global line.form.products
  let b2 := core.option.Option.is_some line.form.star
  let s := alloc.vec.Vec.deref self.plan.nodes
  let s1 := alloc.vec.Vec.deref line.parts
  let i1 ← program.firm.slots_of s s1
  let parts ← lift (own ||| i1)
  let b3 := core.option.Option.is_none line.slot
  let parts1 ←
    if b3
    then
      do
      let s2 := alloc.vec.Vec.deref self.plan.nodes
      let s3 := alloc.vec.Vec.deref self.plan.numbers
      let i2 ← program.firm.number_slots s2 s3
      ok (parts ||| i2)
    else ok parts
  if (b || (¬ b1)) || b2
  then ok (parts1, own)
  else ok (parts1, 0#u32)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::parts_in]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.parts_in_loop.body
  (self : program.Program) (lines : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parts : Std.U32)
  (products : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, products))
  | some i =>
    let i1 ← Slice.index_usize lines i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i1
    let (a, b) ← program.firm.Program.line_parts self l
    let parts1 ← lift (parts ||| a)
    let products1 ← lift (products ||| b)
    ok (cont (iter1, parts1, products1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::parts_in]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.parts_in_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (lines : Slice Std.Usize) (parts : Std.U32) (products : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, parts1, products1) => program.firm.Program.parts_in_loop.body
      self lines iter1 parts1 products1)
    (iter, parts, products)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::parts_in]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.parts_in
  (self : program.Program) (lines : Slice Std.Usize) :
  Result (Std.U32 × Std.U32)
  := do
  let i := Slice.len lines
  program.firm.Program.parts_in_loop { start := 0#usize, «end» := i } self
    lines 0#u32 0#u32

/-- [seed_engine::program::firm::{seed_engine::program::Program}::slots]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.slots
  (self : program.Program) : Result Std.Usize := do
  ok self.plan.terms.slots

/-- [seed_engine::program::firm::{seed_engine::program::Program}::by_slot]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.by_slot_loop.body
  (self : program.Program) (among : Slice Std.Usize) (small1 : program.Ring)
  (ring : program.Ring) (pack : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize)
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, i, i1))
  | some s =>
    let v2 ← program.spread.Program.in_slot self among s
    let s1 := alloc.vec.Vec.deref v2
    let (a, b, groups, single) ←
      program.Program.sorted self s1 small1 ring pack
    let s2 := alloc.vec.Vec.deref a
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize v s2
    let s3 := alloc.vec.Vec.deref b
    let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize v1 s3
    let i2 ← program.larger i groups
    let i3 ← program.larger i1 single
    ok (cont (iter1, v3, v4, i2, i3))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::by_slot]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.by_slot_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (among : Slice Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (small1 : program.Ring) (ring : program.Ring) (pack : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize ×
    Std.Usize)
  := do
  loop
    (fun (iter1, v2, v3, i2, i3) => program.firm.Program.by_slot_loop.body self
      among small1 ring pack iter1 v2 v3 i2 i3)
    (iter, v, v1, i, i1)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::by_slot]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.by_slot
  (self : program.Program) (among : Slice Std.Usize) («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize ×
    Std.Usize)
  := do
  let (small1, ring, pack) ← program.firm.Program.ring_at self «at»
  let i ← program.firm.Program.slots self
  program.firm.Program.by_slot_loop { start := 0#usize, «end» := i } self among
    (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.Usize) 0#usize 0#usize
    small1 ring pack

/-- [seed_engine::program::firm::{seed_engine::program::Program}::draft]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.draft
  (self : program.Program) (among : Slice Std.Usize) (after : Std.Usize)
  («at» : Std.Usize) :
  Result program.firm.Draft
  := do
  let (_, ring, _) ← program.firm.Program.ring_at self «at»
  let (_, _, pack) ← program.firm.Program.ring_at self «at»
  let (small1, whole, groups, single) ←
    program.firm.Program.by_slot self among «at»
  let (blocks, split) ←
    program.Program.eights self ring pack (groups, single) 0#usize
  let s := alloc.vec.Vec.deref small1
  let i ← program.runs.Program.stands self s
  let s1 := alloc.vec.Vec.deref whole
  let i1 ← program.runs.Program.stands self s1
  let i2 ← program.larger i i1
  let stands ← program.larger after i2
  let b ← alloc.vec.Vec.is_empty Global blocks
  if (self.plan.run && (groups = 0#usize)) && (¬ b)
  then
    let v ← program.runs.least single 0#usize
    ok { ring, small := small1, whole, blocks := v, split, single, stands }
  else
    ok
      { ring, small := small1, whole, blocks, split, single := 0#usize, stands
      }

/-- [seed_engine::program::firm::{seed_engine::program::Program}::drafts]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.drafts_loop.body
  (self : program.Program) (among : Slice Std.Usize) (after : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rings : alloc.vec.Vec program.firm.Draft) («open» : Std.Usize)
  (commit : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.firm.Draft) × Std.Usize × Std.Usize) ((alloc.vec.Vec
    program.firm.Draft) × Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rings, «open», commit))
  | some i =>
    let d ← program.firm.Program.draft self among after i
    let b ← alloc.vec.Vec.is_empty Global d.blocks
    let open1 ←
      if b
      then ok «open»
      else
        do
        let i1 := alloc.vec.Vec.len d.blocks
        let i2 ← d.stands + i1
        let i3 ← i2 + 1#usize
        program.larger «open» i3
    let i1 := alloc.vec.Vec.len d.small
    let i2 := alloc.vec.Vec.len d.whole
    let i3 ← i1 + i2
    if i3 > 0#usize
    then
      let commit1 ← program.larger commit d.stands
      let rings1 ← alloc.vec.Vec.push rings d
      ok (cont (iter1, rings1, open1, commit1))
    else
      let (b1, _) ← program.Plan.linked self.plan d.ring
      if b1
      then
        let commit1 ← program.larger commit d.stands
        let rings1 ← alloc.vec.Vec.push rings d
        ok (cont (iter1, rings1, open1, commit1))
      else ok (cont (iter1, rings, open1, commit))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::drafts]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.drafts_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (among : Slice Std.Usize) (after : Std.Usize)
  (rings : alloc.vec.Vec program.firm.Draft) («open» : Std.Usize)
  (commit : Std.Usize) :
  Result ((alloc.vec.Vec program.firm.Draft) × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, rings1, open1, commit1) =>
      program.firm.Program.drafts_loop.body self among after iter1 rings1 open1
      commit1)
    (iter, rings, «open», commit)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::drafts]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.drafts
  (self : program.Program) (among : Slice Std.Usize) (after : Std.Usize) :
  Result ((alloc.vec.Vec program.firm.Draft) × Std.Usize × Std.Usize)
  := do
  let (rings, «open», commit) ←
    program.firm.Program.drafts_loop { start := 0#usize, «end» := 4#usize }
      self among after (alloc.vec.Vec.new program.firm.Draft) 0#usize 0#usize
  let i ← program.larger commit «open»
  let i1 ← i + 1#usize
  ok (rings, «open», i1)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_levels]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.firm_levels_loop.body
  (ring : program.Ring) (blocks : Slice Std.Usize) (weighed : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec program.Place) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Place)) ((alloc.vec.Vec program.Place) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some l =>
    let i ← weighed + 1#usize
    let i1 ← i + l
    let i2 ← Slice.index_usize blocks l
    let i3 ← 2#usize * i2
    let i4 ← i3 - 2#usize
    let («at», self1) ←
      program.Program.step self i1 program.Kind.Kept ring i4
        self.plan.parties.wide
    let (_, self2) ← program.Program.masked self1 «at» program.Family.All 0#u32
    let out1 ← alloc.vec.Vec.push out «at»
    ok (cont (iter1, self2, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_levels]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.firm_levels_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (blocks : Slice Std.Usize) (weighed : Std.Usize)
  (out : alloc.vec.Vec program.Place) :
  Result ((alloc.vec.Vec program.Place) × program.Program)
  := do
  loop
    (fun (iter1, self1, out1) => program.firm.Program.firm_levels_loop.body
      ring blocks weighed iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::firm_levels]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.firm_levels
  (self : program.Program) (ring : program.Ring) (blocks : Slice Std.Usize)
  (weighed : Std.Usize) :
  Result ((alloc.vec.Vec program.Place) × program.Program)
  := do
  let i := Slice.len blocks
  program.firm.Program.firm_levels_loop { start := 0#usize, «end» := i } self
    ring blocks weighed (alloc.vec.Vec.new program.Place)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::lasts]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.lasts_loop.body
  (ring : program.Ring) («open» : Std.Usize) (slots : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec program.firm.Last) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.firm.Last)) ((alloc.vec.Vec program.firm.Last) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some slot =>
    let i ← slots >>> slot
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let (mask, self1) ←
        program.Program.apart self program.Use.Mask ring 1#usize slot none
      let («at», self2) ←
        program.Program.step self1 «open» program.Kind.Open ring 1#usize
          self1.plan.parties.narrow
      let (p, self3) ← program.Program.shown self2 ring 1#usize «open» false
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          program.Step) self3.plan.steps «at»
      let v := index_mut_back { s with «public» := (some p) }
      let (s1, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          program.Step) v «at»
      let v1 := index_mut_back1 { s1 with slot }
      let (blind, self4) ←
        program.Program.apart
          { self3 with plan := { self3.plan with steps := v1 } }
          program.Use.Blind ring 1#usize slot none
      let out1 ←
        alloc.vec.Vec.push out ({ slot, mask, place := «at», blind } :
          program.firm.Last)
      ok (cont (iter1, self4, out1))
    else ok (cont (iter1, self, out))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::lasts]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.lasts_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) («open» : Std.Usize) (slots : Std.U32)
  (out : alloc.vec.Vec program.firm.Last) :
  Result ((alloc.vec.Vec program.firm.Last) × program.Program)
  := do
  loop
    (fun (iter1, self1, out1) => program.firm.Program.lasts_loop.body ring
      «open» slots iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::lasts]:
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Program.lasts
  (self : program.Program) (ring : program.Ring) («open» : Std.Usize)
  (slots : Std.U32) :
  Result ((alloc.vec.Vec program.firm.Last) × program.Program)
  := do
  program.firm.Program.lasts_loop
    { start := 0#usize, «end» := self.plan.terms.slots } self ring «open» slots
    (alloc.vec.Vec.new program.firm.Last)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::sides_of]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.sides_of_loop.body
  (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (tie : Std.Usize)
  (here : Bool) (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← lift (UScalar.cast_fromBool .U32 here)
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v1 tie
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v2 k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v w
    let i1 ← i <<< n.slot
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::sides_of]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.sides_of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (tie : Std.Usize)
  (here : Bool) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.firm.Program.sides_of_loop.body v v1 tie here
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::sides_of]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.sides_of
  (self : program.Program) (tie : Std.Usize) (ring : program.Ring) :
  Result Std.U32
  := do
  let i ← program.Plan.modulus self.plan tie
  let m ← Array.index_usize program.MODULI i
  let here ← program.Ring.Insts.CoreCmpPartialEqRing.eq m.check ring
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      program.Wire)) self.plan.ties tie
  let i1 := alloc.vec.Vec.len v
  program.firm.Program.sides_of_loop { start := 0#usize, «end» := i1 }
    self.plan.nodes self.plan.ties tie here 0#u32

/-- [seed_engine::program::firm::{seed_engine::program::Program}::sides_upto]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.sides_upto_loop.body
  (self : program.Program) (ring : program.Ring)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← program.firm.Program.sides_of self t ring
    let out1 ← lift (out ||| i)
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::sides_upto]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.sides_upto_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.firm.Program.sides_upto_loop.body self ring
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::sides_upto]:
    Source: 'seed-engine/src/program/firm.rs' -/
@[reducible]
def _root_.seed_engine.program.firm.Program.sides_upto
  (self : program.Program) (count : Std.Usize) (ring : program.Ring) :
  Result Std.U32
  := do
  program.firm.Program.sides_upto_loop { start := 0#usize, «end» := count }
    self ring 0#u32

/-- [seed_engine::program::firm::{seed_engine::program::Program}::sides]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.sides
  (self : program.Program) (ring : program.Ring) : Result Std.U32 := do
  let (b, _) ← program.Plan.linked self.plan ring
  let i ← lift (UScalar.cast_fromBool .U32 b)
  let i1 := alloc.vec.Vec.len self.plan.ties
  let i2 ← program.firm.Program.sides_upto self i1 ring
  ok (i ||| i2)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::test]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.test
  (self : program.Program) (d : program.firm.Draft) (after : Std.Usize)
  («open» : Std.Usize) (commit : Std.Usize) :
  Result (program.firm.Test × program.Program)
  := do
  let blocks ←
    if d.single > 0#usize
    then
      do
      let i ← «open» - 1#usize
      let i1 ← i - d.stands
      program.runs.least d.single i1
    else alloc.vec.CloneVec.clone core.clone.CloneUsize d.blocks
  let s := alloc.vec.Vec.deref d.small
  let a ← program.firm.Program.parts_in self s
  let s1 := alloc.vec.Vec.deref d.whole
  let b ← program.firm.Program.parts_in self s1
  let (i, i1) := a
  let (i2, i3) := b
  let parts ← lift (i ||| i2)
  let (b1, run1, weighed) ←
    if self.plan.run
    then do
         let after1 ← commit - 1#usize
         ok (true, true, after1)
    else ok (false, false, after)
  let b2 ← alloc.vec.Vec.is_empty Global blocks
  let (parts1, weighed1) ←
    if b2
    then ok (parts, weighed)
    else
      do
      let weighed2 ←
        if run1
        then
          do
          let i4 ← «open» - 1#usize
          let i5 := alloc.vec.Vec.len blocks
          i4 - i5
        else ok after
      let parts2 ← lift (parts ||| 1#u32)
      ok (parts2, weighed2)
  let s2 := alloc.vec.Vec.deref blocks
  let (levels, self1) ←
    program.firm.Program.firm_levels
      { self with plan := { self.plan with run := b1 }, slot := 0#usize }
      d.ring s2 weighed1
  let b3 ← alloc.vec.Vec.is_empty Global blocks
  let (self2, lasts) ←
    if b3
    then ok (self1, alloc.vec.Vec.new program.firm.Last)
    else
      do
      let i4 ← lift (i1 ||| i3)
      let (lasts1, self3) ← program.firm.Program.lasts self1 d.ring «open» i4
      ok (self3, lasts1)
  let sides ← program.firm.Program.sides self2 d.ring
  let (rows, self3) ← program.firm.Program.blind self2 d.ring parts1
  let (gap, self4) ← program.firm.Program.blind self3 d.ring sides
  let small1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize d.small
  let whole ← alloc.vec.CloneVec.clone core.clone.CloneUsize d.whole
  ok
    ({
       ring := d.ring,
       small := small1,
       whole,
       weighed := weighed1,
       blocks,
       split := d.split,
       levels,
       lasts,
       rows,
       gap
     }, self4)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::tallied]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.tallied_loop0.body
  (p : program.Plan) (iter : core.ops.range.Range Std.Usize) (free : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some r =>
    let o1 ← program.firm.Plan.commit_in p r
    let b := core.option.Option.is_none o1
    ok (cont (iter1, free && b))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::tallied]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.tallied_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (free : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, free1) => program.firm.Program.tallied_loop0.body p iter1
      free1)
    (iter, free)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::tallied]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.tallied_loop1.body
  (after : Std.Usize) (rings : alloc.vec.Vec program.firm.Draft)
  («open» : Std.Usize) (commit : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (tests : alloc.vec.Vec program.firm.Test) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.firm.Test)) (program.Program × (alloc.vec.Vec
    program.firm.Test)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, tests))
  | some i =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Draft) rings i
    let (t, self1) ← program.firm.Program.test self d after «open» commit
    let tests1 ← alloc.vec.Vec.push tests t
    ok (cont (iter1, self1, tests1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::tallied]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.tallied_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (after : Std.Usize) (rings : alloc.vec.Vec program.firm.Draft)
  («open» : Std.Usize) (commit : Std.Usize)
  (tests : alloc.vec.Vec program.firm.Test) :
  Result (program.Program × (alloc.vec.Vec program.firm.Test))
  := do
  loop
    (fun (iter1, self1, tests1) => program.firm.Program.tallied_loop1.body
      after rings «open» commit iter1 self1 tests1)
    (iter, self, tests)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::tallied]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.tallied
  (self : program.Program) (among : Slice Std.Usize) (after : Std.Usize) :
  Result (program.Check × program.Program)
  := do
  let (rings, «open», commit) ← program.firm.Program.drafts self among after
  let b ← alloc.vec.Vec.is_empty Global rings
  let i ← commit - 1#usize
  let i1 ← commit + 2#usize
  let free ←
    program.firm.Program.tallied_loop0 { start := i, «end» := i1 } self.plan (¬
      b)
  let self1 ← program.Program.need self free
  let regions := alloc.vec.Vec.len self1.plan.regions
  let wires := alloc.vec.Vec.len self1.plan.nodes
  let i2 := alloc.vec.Vec.len rings
  let (self2, tests) ←
    program.firm.Program.tallied_loop1 { start := 0#usize, «end» := i2 } self1
      after rings «open» commit (alloc.vec.Vec.new program.firm.Test)
  let i3 := alloc.vec.Vec.len self2.plan.regions
  let i4 := alloc.vec.Vec.len self2.plan.nodes
  let (name1, _) := self2.name
  let rule1 ← rule.CHECKS
  let (f, extra_back) ←
    program.firm.Program.extra { self2 with slot := self.slot }
  let v ←
    alloc.vec.Vec.push f.tallies
      ({
         «name» := name1,
         tests,
         commit,
         regions := (regions, i3),
         wires := (wires, i4),
         rule := rule1
       } : program.firm.Tallied)
  let self3 := extra_back { f with tallies := v }
  let (f1, extra_back1) ← program.firm.Program.extra self3
  let i5 := alloc.vec.Vec.len f1.tallies
  let i6 ← i5 - 1#usize
  let self4 := extra_back1 f1
  ok (i6, self4)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::knowers]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.knowers_loop.body
  (self : program.Program) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (known : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32)
    (program.Program × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, known))
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes a
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes b
    let i ← lift (n.known &&& n1.known)
    let known1 ← lift (known &&& i)
    ok (cont (iter1, known1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::knowers]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.knowers_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (known : Std.U32) :
  Result (program.Program × Std.U32)
  := do
  loop
    (fun (iter1, known1) => program.firm.Program.knowers_loop.body self v iter1
      known1)
    (iter, known)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::knowers]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.knowers
  (self : program.Program) (line : program.Line) : Result Std.U32 := do
  let known ← program.Program.holders self
  let i := alloc.vec.Vec.len line.form.products
  let (self1, known1) ←
    program.firm.Program.knowers_loop { start := 0#usize, «end» := i } self
      line.form.products known
  match line.form.linear with
  | none => ok known1
  | some w =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self1.plan.nodes w
    ok (known1 &&& n.known)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::claimers]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.claimers_loop.body
  (self : program.Program) (lines : Slice program.Line)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × Bool) ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some i =>
    let l ← Slice.index_usize lines i
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq l.ring program.Ring.Bit
    let l1 ← Slice.index_usize lines i
    let b1 := core.option.Option.is_none l1.wire
    let l2 ← Slice.index_usize lines i
    let b2 := core.option.Option.is_none l2.public
    if (b && b1) && b2
    then
      let l3 ← Slice.index_usize lines i
      let known ← program.firm.Program.knowers self l3
      let i1 ← core.num.U32.trailing_zeros known
      let i2 ← lift (UScalar.cast .Usize i1)
      let out1 ← alloc.vec.Vec.push out (i, i2)
      let i3 ← core.num.U32.count_ones known
      ok (cont (iter1, out1, good && (i3 = 1#u32)))
    else ok (cont (iter1, out, good))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::claimers]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.claimers_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (lines : Slice program.Line) (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  (good : Bool) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => program.firm.Program.claimers_loop.body self
      lines iter1 out1 good1)
    (iter, out, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::claimers]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.claimers
  (self : program.Program) (lines : Slice program.Line) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Bool)
  := do
  let i := Slice.len lines
  program.firm.Program.claimers_loop { start := 0#usize, «end» := i } self
    lines (alloc.vec.Vec.new (Std.Usize × Std.Usize)) true

/-- [seed_engine::program::firm::{seed_engine::program::Program}::owners]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.owners_loop.body
  (v : alloc.vec.Vec program.Dealer) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let i2 ← i / 2#usize
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) v i2
    let out1 ← alloc.vec.Vec.push out (i1, d.owner)
    ok (cont (iter1, out1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::owners]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.owners_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v : alloc.vec.Vec program.Dealer) (first : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => program.firm.Program.owners_loop.body v first iter1
      out1)
    (iter, out)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::owners]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.owners
  (self : program.Program) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Bool)
  := do
  let s := alloc.vec.Vec.deref self.plan.lines
  let (out, good) ← program.firm.Program.claimers self s
  match self.plan.link with
  | none => ok (out, good)
  | some link1 =>
    let i := alloc.vec.Vec.len self.plan.lines
    let i1 := alloc.vec.Vec.len link1.dealers
    let i2 ← 2#usize * i1
    let first ← i - i2
    let i3 := alloc.vec.Vec.len link1.dealers
    let i4 ← 2#usize * i3
    let out1 ←
      program.firm.Program.owners_loop { start := 0#usize, «end» := i4 } out
        link1.dealers first
    ok (out1, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::in_reach]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.in_reach_loop0.body
  (v : alloc.vec.Vec program.Node) (reveal : Std.Usize)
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
    ok (cont (iter1, good && (n.ready < reveal)))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::in_reach]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.in_reach_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (reveal : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Program.in_reach_loop0.body v reveal
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::in_reach]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.in_reach_loop1.body
  (v : alloc.vec.Vec program.Shown) (reveal : Std.Usize)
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
    ok (cont (iter1, good && (s.ready < reveal)))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::in_reach]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.in_reach_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Shown)
  (reveal : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Program.in_reach_loop1.body v reveal
      iter1 good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::in_reach]: loop body 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.in_reach_loop2.body
  (reach : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some c =>
    let i ← Array.index_usize reach c
    let a ← firm.spot.ENDS
    let i1 ← Array.index_usize a c
    ok (cont (iter1, good && (i <= i1)))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::in_reach]: loop 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.in_reach_loop2
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (reach : Array Std.Usize 4#usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Program.in_reach_loop2.body reach iter1
      good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::in_reach]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.in_reach (self : program.Program) : Result Bool := do
  let reveal := alloc.vec.Vec.len self.plan.rounds
  let i := alloc.vec.Vec.len self.plan.nodes
  let good ←
    program.firm.Program.in_reach_loop0 { start := 0#usize, «end» := i }
      self.plan.nodes reveal (reveal < 256#usize)
  let i1 := alloc.vec.Vec.len self.plan.publics
  let good1 ←
    program.firm.Program.in_reach_loop1 { start := 0#usize, «end» := i1 }
      self.plan.publics reveal good
  let reach ← program.firm.Plan.reach self.plan
  let s ← lift (Array.to_slice reach)
  let i2 := Slice.len s
  program.firm.Program.in_reach_loop2 { start := 0#usize, «end» := i2 } good1
    reach

/-- [seed_engine::program::firm::{seed_engine::program::Program}::finish_firm]: loop body 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.finish_firm_loop0.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i => let all1 ← alloc.vec.Vec.push all i
              ok (cont (iter1, all1))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::finish_firm]: loop 0:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.finish_firm_loop0
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => program.firm.Program.finish_firm_loop0.body iter1
      all1)
    (iter, all)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::finish_firm]: loop body 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.finish_firm_loop1.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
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
    let b : Bool ←
      match s.kind with
      | program.Kind.Input _ => ok false
      | program.Kind.Note _ => ok false
      | program.Kind.Kept => ok false
      | program.Kind.Open => ok false
      | program.Kind.Loose _ => ok true
      | program.Kind.Sum => ok false
      | program.Kind.Cut _ => ok true
    ok (cont (iter1, good && (¬ b)))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::finish_firm]: loop 1:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.finish_firm_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.firm.Program.finish_firm_loop1.body v iter1
      good1)
    (iter, good)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::finish_firm]: loop body 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.firm.Program.finish_firm_loop2.body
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
    let i1 ← s.round - 1#usize
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) v1 i1
    let v3 ← alloc.vec.Vec.push v2 i
    let v4 := index_mut_back v3
    ok (cont (iter1, v4))

/-- [seed_engine::program::firm::{seed_engine::program::Program}::finish_firm]: loop 2:
    Source: 'seed-engine/src/program/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.program.firm.Program.finish_firm_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, v2) => program.firm.Program.finish_firm_loop2.body v iter1 v2)
    (iter, v1)

/-- [seed_engine::program::firm::{seed_engine::program::Program}::finish_firm]:
    Source: 'seed-engine/src/program/firm.rs' -/
def _root_.seed_engine.program.firm.Program.finish_firm
  (self : program.Program) (weighed : Std.Usize) :
  Result (core.result.Result program.Plan Abort)
  := do
  let (owners, good) ← program.firm.Program.owners self
  let i := alloc.vec.Vec.len self.plan.lines
  let all ←
    program.firm.Program.finish_firm_loop0 { start := 0#usize, «end» := i }
      (alloc.vec.Vec.new Std.Usize)
  let i1 := alloc.vec.Vec.len self.plan.steps
  let good1 ←
    program.firm.Program.finish_firm_loop1 { start := 0#usize, «end» := i1 }
      self.plan.steps good
  let b ← program.firm.Plan.searchable self.plan
  let self1 ← program.Program.need self (good1 && b)
  let (f, extra_back) ← program.firm.Program.extra self1
  let self2 := extra_back { f with owners }
  let s := alloc.vec.Vec.deref all
  let (check1, self3) ← program.firm.Program.tallied self2 s weighed
  let b1 ← program.firm.Plan.tallies_once self3.plan
  let self4 ← program.Program.need self3 b1
  if self4.refused
  then ok (core.result.Result.Err Abort.Order)
  else
    let self5 ← program.Program.place_regions self4
    let i2 ← program.firm.Program.reveal self5 check1
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
        (alloc.vec.Vec.new Std.Usize) i2
    let i3 := alloc.vec.Vec.len self5.plan.steps
    let v1 ←
      program.firm.Program.finish_firm_loop2 { start := 0#usize, «end» := i3 }
        self5.plan.steps v
    let b2 ←
      program.firm.Program.in_reach
        { self5 with plan := { self5.plan with rounds := v1 } }
    let self6 ←
      program.Program.need
        { self5 with plan := { self5.plan with rounds := v1 } } b2
    if self6.refused
    then ok (core.result.Result.Err Abort.Order)
    else ok (core.result.Result.Ok self6.plan)

end seed_engine
