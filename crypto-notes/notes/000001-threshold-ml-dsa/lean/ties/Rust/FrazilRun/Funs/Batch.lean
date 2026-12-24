-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRun.Types
import Rust.FrazilRun.Funs.Fixed
import Rust.FrazilRun.Funs.Profile
import Rust.FrazilRun.Funs.SeedEngineSrcProgram
import Rust.Std.Extra.SliceVecNe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::batch::{impl frazil::tables::Gates<seed_engine::program::Wire> for frazil::batch::Builder}::keep]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.Insts.FrazilTablesGatesWire.keep
  (self : batch.Builder)
  (products : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Wire)) (linear : Option seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × batch.Builder)
  := do
  let (w, p) ←
    seed_engine.program.Program.keep self.program
      { products, linear, star := none } self.all 0#usize
  ok (w, { self with program := p })

/-- [frazil::batch::{impl frazil::tables::Gates<seed_engine::program::Wire> for frazil::batch::Builder}::last]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.Insts.FrazilTablesGatesWire.last
  (self : batch.Builder)
  (products : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Wire)) (linear : Option seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × batch.Builder)
  := do
  if self.fixed
  then
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) products 0#usize
    let i ← seed_engine.program.Program.count self.program w
    let (mask, p) ←
      seed_engine.program.Program.given self.program
        seed_engine.program.Ring.Bit i 0#usize 0#u32
    let (p1, w1) ←
      match linear with
      | none => ok (p, mask)
      | some x =>
        do
        let s ← lift (Array.to_slice (Array.make 2#usize [ x, mask ]))
        let (mask1, p2) ← seed_engine.program.Program.sum_of p s false
        ok (p2, mask1)
    let (p2, p3) ←
      seed_engine.program.Program.open p1
        { products, linear := (some w1), star := none } self.all 0#usize
    let v ← alloc.vec.Vec.push self.opened p2
    ok (mask, { self with program := p3, opened := v })
  else batch.Builder.Insts.FrazilTablesGatesWire.keep self products linear

/-- [frazil::batch::{impl frazil::tables::Gates<seed_engine::program::Wire> for frazil::batch::Builder}::sum]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.Insts.FrazilTablesGatesWire.sum
  (self : batch.Builder) (parts : Slice seed_engine.program.Wire) (one : Bool)
  :
  Result (seed_engine.program.Wire × batch.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.sum_of self.program parts one
  ok (w, { self with program := p })

/-- Trait implementation: [frazil::batch::{impl frazil::tables::Gates<seed_engine::program::Wire> for frazil::batch::Builder}]
    Source: 'frazil/src/batch.rs' -/
@[reducible]
def _root_.frazil.batch.Builder.Insts.FrazilTablesGatesWire : tables.Gates batch.Builder
  seed_engine.program.Wire := {
  coremarkerCopyInst := seed_engine.program.Wire.Insts.CoreMarkerCopy
  sum := batch.Builder.Insts.FrazilTablesGatesWire.sum
  keep := batch.Builder.Insts.FrazilTablesGatesWire.keep
  last := batch.Builder.Insts.FrazilTablesGatesWire.last
}

/-- [frazil::batch::levers::{impl frazil::tables::levers::Lanes<seed_engine::program::Public, seed_engine::program::Wire> for frazil::batch::Builder}::times]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.Builder.Insts.FrazilTablesLeversLanesPublicWire.times
  (self : batch.Builder) (x : seed_engine.program.Wire)
  («by» : seed_engine.program.Public) :
  Result (seed_engine.program.Wire × batch.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.and self.program x «by»
  ok (w, { self with program := p })

/-- [frazil::batch::levers::{impl frazil::tables::levers::Lanes<seed_engine::program::Public, seed_engine::program::Wire> for frazil::batch::Builder}::open]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.Builder.Insts.FrazilTablesLeversLanesPublicWire.open
  (self : batch.Builder) (x : seed_engine.program.Wire) :
  Result (seed_engine.program.Public × batch.Builder)
  := do
  let f ← seed_engine.program.Form.impl.linear x
  let (p, p1) ←
    seed_engine.program.Program.open self.program f self.all 0#usize
  ok (p, { self with program := p1 })

/-- [frazil::batch::levers::{impl frazil::tables::levers::Lanes<seed_engine::program::Public, seed_engine::program::Wire> for frazil::batch::Builder}::join]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.Builder.Insts.FrazilTablesLeversLanesPublicWire.join
  (self : batch.Builder)
  (parts : Slice (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (seed_engine.program.Wire × batch.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.concat self.program parts
  ok (w, { self with program := p })

/-- Trait implementation: [frazil::batch::levers::{impl frazil::tables::levers::Lanes<seed_engine::program::Public, seed_engine::program::Wire> for frazil::batch::Builder}]
    Source: 'frazil/src/batch/levers.rs' -/
@[reducible]
def _root_.frazil.batch.Builder.Insts.FrazilTablesLeversLanesPublicWire : tables.levers.Lanes
  batch.Builder seed_engine.program.Public seed_engine.program.Wire := {
  GatesInst := batch.Builder.Insts.FrazilTablesGatesWire
  coremarkerCopyInst := seed_engine.program.Public.Insts.CoreMarkerCopy
  join := batch.Builder.Insts.FrazilTablesLeversLanesPublicWire.join
  «open» := batch.Builder.Insts.FrazilTablesLeversLanesPublicWire.open
  times := batch.Builder.Insts.FrazilTablesLeversLanesPublicWire.times
}

/-- [frazil::batch::levers::{impl core::default::Default for frazil::batch::levers::Added}::default]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Added.Insts.CoreDefaultDefault.default
  : Result batch.levers.Added := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.program.Wire
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.program.Public
  ok { pieces := v, shown := v1 }

/-- Trait implementation: [frazil::batch::levers::{impl core::default::Default for frazil::batch::levers::Added}]
    Source: 'frazil/src/batch/levers.rs' -/
@[reducible]
def _root_.frazil.batch.levers.Added.Insts.CoreDefaultDefault : core.default.Default
  batch.levers.Added := {
  default := batch.levers.Added.Insts.CoreDefaultDefault.default
}

/-- [frazil::batch::levers::width]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.width (a : Std.Usize) : Result Std.Usize := do
  4#usize + a

/-- [frazil::batch::levers::ring]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.ring
  (p : profile.Profile) (a : Std.Usize) : Result Std.Usize := do
  let i ← profile.Profile.ring p a
  let b ← levers.Profile.pulls p levers.HALF
  let i1 ← lift (UScalar.cast_fromBool .Usize b)
  i - i1

/-- [frazil::batch::{frazil::batch::Builder}::bits]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Builder.bits_loop.body
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × batch.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some _ =>
    let (w, p) ←
      seed_engine.program.Program.source self.program
        seed_engine.program.Family.All seed_engine.program.Ring.Bit lanes
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, { self with program := p }, out1))

/-- [frazil::batch::{frazil::batch::Builder}::bits]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Builder.bits_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (lanes : Std.Usize) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × batch.Builder)
  := do
  loop
    (fun (iter1, self1, out1) => batch.Builder.bits_loop.body lanes iter1 self1
      out1)
    (iter, self, out)

/-- [frazil::batch::{frazil::batch::Builder}::bits]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.bits
  (self : batch.Builder) (count : Std.Usize) (lanes : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × batch.Builder)
  := do
  let out := alloc.vec.Vec.with_capacity seed_engine.program.Wire count
  batch.Builder.bits_loop { start := 0#usize, «end» := count } self lanes out

/-- [frazil::batch::levers::{frazil::batch::Builder}::fair]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.fair
  (self : batch.Builder) (p : profile.Profile) (short : Bool) (a : Std.Usize)
  (lanes : Std.Usize) :
  Result ((Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize) ×
    batch.Builder)
  := do
  let b ← levers.Profile.pulls p levers.SHARED
  if b
  then
    let b1 ← levers.Profile.pulls p levers.HALF
    let k ← tables.levers.tables p.row b1
    if short
    then
      let i ← batch.levers.width a
      let d ← Array.index_usize k a
      let i1 ← i + d.cells.bits
      let (v, self1) ← batch.Builder.bits self i1 lanes
      ok (Array.make 2#usize [ v, alloc.vec.Vec.new seed_engine.program.Wire ],
        self1)
    else
      let d ← Array.index_usize k a
      let i ← tables.levers.Deeper.own_bits d
      let (own, self1) ← batch.Builder.bits self i lanes
      let d1 ← Array.index_usize k a
      let i1 ← tables.levers.Deeper.coin_bits d1
      let i2 ← tables.levers.COINS * lanes
      let i3 ← i2 / tables.levers.GROUP
      let (v, self2) ← batch.Builder.bits self1 i1 i3
      ok (Array.make 2#usize [ own, v ], self2)
  else
    let i ← batch.levers.width a
    let c ← tables.constants p.row
    let t ← Array.index_usize c.cells a
    let i1 ← i + t.bits
    let (v, self1) ← batch.Builder.bits self i1 lanes
    ok (Array.make 2#usize [ v, alloc.vec.Vec.new seed_engine.program.Wire ],
      self1)

/-- [frazil::batch::{frazil::batch::Builder}::magnitude]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.magnitude
  (self : batch.Builder) (p : profile.Profile) (short : Bool) (a : Std.Usize)
  (fair : Slice seed_engine.program.Wire) :
  Result ((alloc.vec.Vec (tables.Terms seed_engine.program.Wire)) ×
    batch.Builder)
  := do
  let k ← tables.constants p.row
  let t ← Array.index_usize k.cells a
  let width ← tables.Table.index t
  if short
  then
    let t1 ← Array.index_usize k.cells a
    let v ← tables.digits width
    let s := alloc.vec.Vec.deref v
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.program.Wire)
        fair { «end» := width }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice
        seed_engine.program.Wire) fair { start := width }
    tables.alias batch.Builder.Insts.FrazilTablesGatesWire self t1 s s1 s2
  else
    let v ← Array.index_usize k.rows a
    let s := alloc.vec.Vec.deref v
    let i ← width - 1#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.program.Wire)
        fair { «end» := i }
    let i1 ← width - 1#usize
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice
        seed_engine.program.Wire) fair { start := i1 }
    tables.rows batch.Builder.Insts.FrazilTablesGatesWire self s s1 s2

/-- [frazil::batch::levers::{frazil::batch::Builder}::forms]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.forms
  (self : batch.Builder) (p : profile.Profile) (short : Bool) (a : Std.Usize)
  (fair : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize) :
  Result ((alloc.vec.Vec (tables.Terms seed_engine.program.Wire)) ×
    batch.Builder)
  := do
  let b ← levers.Profile.pulls p levers.SHARED
  if b
  then
    let b1 ← levers.Profile.pulls p levers.HALF
    let k ← tables.levers.tables p.row b1
    let w ← batch.levers.width a
    if short
    then
      let d ← Array.index_usize k a
      let v ← tables.digits w
      let s := alloc.vec.Vec.deref v
      let v1 ← Array.index_usize fair 0#usize
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          seed_engine.program.Wire) v1 { «end» := w }
      let v2 ← Array.index_usize fair 0#usize
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          seed_engine.program.Wire) v2 { start := w }
      tables.alias batch.Builder.Insts.FrazilTablesGatesWire self d.cells s s1
        s2
    else
      let v ← Array.index_usize fair 0#usize
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Wire) v 0#usize
      let i ← seed_engine.program.Program.count self.program w1
      let groups ← i / tables.levers.GROUP
      let d ← Array.index_usize k a
      let v1 ← Array.index_usize fair 0#usize
      let s := alloc.vec.Vec.deref v1
      let v2 ← Array.index_usize fair 1#usize
      let s1 := alloc.vec.Vec.deref v2
      tables.levers.shared
        batch.Builder.Insts.FrazilTablesLeversLanesPublicWire self d (s, s1)
        groups
  else
    let v ← Array.index_usize fair 0#usize
    let s := alloc.vec.Vec.deref v
    batch.Builder.magnitude self p short a s

/-- [frazil::batch::{frazil::batch::Builder}::keep_under]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.keep_under
  (self : batch.Builder) (sum : tables.Terms seed_engine.program.Wire)
  (further : Option seed_engine.program.Wire)
  (drawn : seed_engine.program.Wire) :
  Result (seed_engine.program.Public × batch.Builder)
  := do
  let ((products, linear), self1) ←
    tables.Terms.form seed_engine.program.Wire.Insts.CoreMarkerCopy
      batch.Builder.Insts.FrazilTablesGatesWire sum self further
  let ((_, p), p1) ←
    seed_engine.program.Program.keep_under self1.program
      { products, linear, star := none } self1.all 0#usize drawn
  ok (p, { self1 with program := p1 })

/-- [frazil::batch::{frazil::batch::Builder}::under]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Builder.under_loop.body
  (further : Option seed_engine.program.Wire)
  (sums : alloc.vec.Vec (tables.Terms seed_engine.program.Wire))
  (self : batch.Builder) (lifts : Slice batch.Lift) (ready : Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (tables.Terms seed_engine.program.Wire))
    × batch.Builder × (Slice batch.Lift) × Std.Usize × Std.Usize) (Std.Usize ×
    batch.Builder × (Slice batch.Lift)))
  := do
  let (o, sums1) ← alloc.vec.Vec.pop Global sums
  match o with
  | none => ok (done (ready, self, lifts))
  | some sum =>
    let l ← Slice.index_usize lifts i
    let (reply, self1) ← batch.Builder.keep_under self sum further l.drawn
    let i1 ← seed_engine.program.Program.ready_public self1.program reply
    let ready1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize ready i1
    let i2 ← i + 1#usize
    let (l1, index_mut_back) ← Slice.index_mut_usize lifts i
    let s := index_mut_back { l1 with kept := (some reply) }
    ok (cont (sums1, self1, s, ready1, i2))

/-- [frazil::batch::{frazil::batch::Builder}::under]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Builder.under_loop
  (sums : alloc.vec.Vec (tables.Terms seed_engine.program.Wire))
  (self : batch.Builder) (further : Option seed_engine.program.Wire)
  (lifts : Slice batch.Lift) (ready : Std.Usize) (i : Std.Usize) :
  Result (Std.Usize × batch.Builder × (Slice batch.Lift))
  := do
  loop
    (fun (sums1, self1, lifts1, ready1, i1) => batch.Builder.under_loop.body
      further sums1 self1 lifts1 ready1 i1)
    (sums, self, lifts, ready, i)

/-- [frazil::batch::{frazil::batch::Builder}::under]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.under
  (self : batch.Builder)
  (sums : alloc.vec.Vec (tables.Terms seed_engine.program.Wire))
  (further : Option seed_engine.program.Wire) (lifts : Slice batch.Lift)
  («at» : Std.Usize) :
  Result (Std.Usize × batch.Builder × (Slice batch.Lift))
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
  let s1 ← lift (core.slice.Slice.reverse s)
  let sums1 := deref_mut_back s1
  batch.Builder.under_loop sums1 self further lifts 0#usize «at»

/-- [frazil::batch::{frazil::batch::Builder}::lift]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.lift
  (self : batch.Builder) (n : Std.Usize) (lanes : Std.Usize) :
  Result (batch.Lift × batch.Builder)
  := do
  let (drawn, p) ←
    seed_engine.program.Program.source self.program
      seed_engine.program.Family.All (seed_engine.program.Ring.Z n) lanes
  if n > 1#usize
  then
    let f ← seed_engine.program.Form.product drawn drawn (some drawn)
    let (square, p1) ← seed_engine.program.Program.open p f self.all 0#usize
    ok ({ drawn, square := (some square), kept := none },
      { self with program := p1 })
  else ok ({ drawn, square := none, kept := none }, { self with program := p })

/-- [frazil::batch::{frazil::batch::Builder}::lifts]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Builder.lifts_loop.body
  (n : Std.Usize) (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder) (out : alloc.vec.Vec batch.Lift) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec batch.Lift)) ((alloc.vec.Vec batch.Lift) × batch.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let i1 ← n - i
    let (l, self1) ← batch.Builder.lift self i1 lanes
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, self1, out1))

/-- [frazil::batch::{frazil::batch::Builder}::lifts]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Builder.lifts_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (n : Std.Usize) (lanes : Std.Usize) (out : alloc.vec.Vec batch.Lift) :
  Result ((alloc.vec.Vec batch.Lift) × batch.Builder)
  := do
  loop
    (fun (iter1, self1, out1) => batch.Builder.lifts_loop.body n lanes iter1
      self1 out1)
    (iter, self, out)

/-- [frazil::batch::{frazil::batch::Builder}::lifts]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.lifts
  (self : batch.Builder) (n : Std.Usize) (count : Std.Usize)
  (lanes : Std.Usize) :
  Result ((alloc.vec.Vec batch.Lift) × batch.Builder)
  := do
  let i ← count + 1#usize
  let out := alloc.vec.Vec.with_capacity batch.Lift i
  batch.Builder.lifts_loop { start := 0#usize, «end» := count } self n lanes
    out

/-- [frazil::batch::levers::{frazil::batch::Builder}::squared]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.squared
  (self : batch.Builder) (p : profile.Profile) (p1 : (Bool × Std.Usize))
  (lanes : Std.Usize) (without : Std.U64) (_out : batch.levers.Added) :
  Result (((alloc.vec.Vec batch.Lift) × Std.Usize) × batch.Builder ×
    batch.levers.Added)
  := do
  let (short, a) := p1
  let (fair, self1) ← batch.levers.Builder.fair self p short a lanes
  let w ← batch.levers.width a
  let i ← rule.SIGN
  let b ← rule.holds without i
  let less ← lift (UScalar.cast_fromBool .Usize (¬ b))
  let i1 ← batch.levers.ring p a
  let (lifts, self2) ← batch.Builder.lifts self1 i1 w lanes
  let i2 ← batch.levers.ring p a
  let b1 ← levers.Profile.pulls p levers.HALF
  let i3 ← lift (UScalar.cast_fromBool .Usize b1)
  let i4 ← w * i3
  let i5 ← i2 - i4
  let i6 ← i5 - less
  let (l, self3) ← batch.Builder.lift self2 i6 lanes
  let lifts1 ← alloc.vec.Vec.push lifts l
  let (sums, self4) ← batch.levers.Builder.forms self3 p short a fair
  let l1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Lift)
      lifts1 w
  let (sign, p2) ← seed_engine.program.Program.low self4.program l1.drawn
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lifts1)
  let (ready, self5, s1) ←
    batch.Builder.under { self4 with program := p2 } sums (some sign) s 0#usize
  let lifts2 := deref_mut_back s1
  ok ((lifts2, ready), self5, _out)

/-- [frazil::batch::levers::{frazil::batch::Builder}::pieces]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.Builder.pieces_loop0.body
  (i : Std.Usize) (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (batch.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some k =>
    let i1 ← k % i
    let i2 ← 1#u32 <<< i1
    let (w, p) ←
      seed_engine.program.Program.source self.program
        (seed_engine.program.Family.One i2) seed_engine.program.Ring.Bit lanes
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, { self with program := p }, out1))

/-- [frazil::batch::levers::{frazil::batch::Builder}::pieces]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.Builder.pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (i : Std.Usize) (lanes : Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (batch.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, self1, out1) => batch.levers.Builder.pieces_loop0.body i lanes
      iter1 self1 out1)
    (iter, self, out)

/-- [frazil::batch::levers::{frazil::batch::Builder}::pieces]: loop body 1:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.Builder.pieces_loop1.body
  (i : Std.Usize) (columns : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × batch.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some k =>
    let i1 ← columns - 1#usize
    let i2 ← i1 * i
    let i3 ← i2 + k
    let top ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) out i3
    let s ← lift (Array.to_slice (Array.make 2#usize [ top, top ]))
    let (w, self1) ← batch.Builder.Insts.FrazilTablesGatesWire.sum self s false
    let i4 ← columns - 1#usize
    let i5 ← i4 * i
    let i6 ← i5 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) out i6
    let out1 := index_mut_back w
    ok (cont (iter1, self1, out1))

/-- [frazil::batch::levers::{frazil::batch::Builder}::pieces]: loop 1:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.Builder.pieces_loop1
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (i : Std.Usize) (columns : Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × batch.Builder)
  := do
  loop
    (fun (iter1, self1, out1) => batch.levers.Builder.pieces_loop1.body i
      columns iter1 self1 out1)
    (iter, self, out)

/-- [frazil::batch::levers::{frazil::batch::Builder}::pieces]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.pieces
  (self : batch.Builder) (p : profile.Profile) (columns : Std.Usize)
  (lanes : Std.Usize) (without : Std.U64) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × batch.Builder)
  := do
  let i ← columns * p.n
  let out := alloc.vec.Vec.with_capacity seed_engine.program.Wire i
  let i1 ← columns * p.n
  let (self1, out1) ←
    batch.levers.Builder.pieces_loop0 { start := 0#usize, «end» := i1 } self
      p.n lanes out
  let i2 ← rule.PIECES
  let b ← rule.holds without i2
  let i3 ← if b
           then ok 0#usize
           else ok p.n
  batch.levers.Builder.pieces_loop1 { start := 0#usize, «end» := i3 } self1 
    p.n columns out1

/-- [frazil::batch::levers::{frazil::batch::Builder}::signed]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.Builder.signed_loop.body
  (bits : Slice seed_engine.program.Wire) (sign : seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (batch.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let w ← Slice.index_usize bits i
    let s ← lift (Array.to_slice (Array.make 2#usize [ w, sign ]))
    let (w1, self1) ←
      batch.Builder.Insts.FrazilTablesGatesWire.sum self s false
    let out1 ← alloc.vec.Vec.push out w1
    ok (cont (iter1, self1, out1))

/-- [frazil::batch::levers::{frazil::batch::Builder}::signed]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.Builder.signed_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (bits : Slice seed_engine.program.Wire) (sign : seed_engine.program.Wire)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (batch.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, self1, out1) => batch.levers.Builder.signed_loop.body bits
      sign iter1 self1 out1)
    (iter, self, out)

/-- [frazil::batch::levers::{frazil::batch::Builder}::signed]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.signed
  (self : batch.Builder) (bits : Slice seed_engine.program.Wire)
  (sign : seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × batch.Builder)
  := do
  let i := Slice.len bits
  let i1 ← i + 1#usize
  let out := alloc.vec.Vec.with_capacity seed_engine.program.Wire i1
  let i2 := Slice.len bits
  let (self1, out1) ←
    batch.levers.Builder.signed_loop { start := 0#usize, «end» := i2 } self
      bits sign out
  let s ← lift (Array.to_slice (Array.make 1#usize [ sign ]))
  let (w, self2) ← batch.Builder.Insts.FrazilTablesGatesWire.sum self1 s true
  let out2 ← alloc.vec.Vec.push out1 w
  ok (out2, self2)

/-- [frazil::batch::levers::{frazil::batch::Builder}::added]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.Builder.added_loop.body
  (lanes : Std.Usize) (above : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (lifts : alloc.vec.Vec batch.Lift) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec batch.Lift)) (batch.Builder × (alloc.vec.Vec batch.Lift)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, lifts))
  | some _ =>
    let i ← above - 1#usize
    let (l, self1) ← batch.Builder.lift self i lanes
    let lifts1 ← alloc.vec.Vec.push lifts l
    ok (cont (iter1, self1, lifts1))

/-- [frazil::batch::levers::{frazil::batch::Builder}::added]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.Builder.added_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (lanes : Std.Usize) (above : Std.Usize) (lifts : alloc.vec.Vec batch.Lift) :
  Result (batch.Builder × (alloc.vec.Vec batch.Lift))
  := do
  loop
    (fun (iter1, self1, lifts1) => batch.levers.Builder.added_loop.body lanes
      above iter1 self1 lifts1)
    (iter, self, lifts)

/-- [frazil::batch::levers::{frazil::batch::Builder}::added]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.added
  (self : batch.Builder) (p : profile.Profile) (a : Std.Usize)
  (lanes : Std.Usize) (without : Std.U64) (out : batch.levers.Added) :
  Result (((alloc.vec.Vec batch.Lift) × Std.Usize) × batch.Builder ×
    batch.levers.Added)
  := do
  let (fair, self1) ← batch.levers.Builder.fair self p false a lanes
  let (sign, self2) ← batch.Builder.bits self1 1#usize lanes
  let i ← batch.levers.ring p a
  let i1 ← batch.levers.width a
  let i2 ← i - i1
  let above ← i2 - 1#usize
  let i3 ← batch.levers.width a
  let i4 ← i3 + 1#usize
  let (v, self3) ← batch.levers.Builder.pieces self2 p i4 lanes without
  let (sums, self4) ← batch.levers.Builder.forms self3 p false a fair
  let (bits, self5) ←
    tables.levers.kept batch.Builder.Insts.FrazilTablesGatesWire self4 sums
  let s := alloc.vec.Vec.deref bits
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) sign 0#usize
  let (x, self6) ← batch.levers.Builder.signed self5 s w
  let b ← levers.Profile.pulls p levers.HALF
  let first ←
    if b
    then ok (alloc.vec.Vec.new seed_engine.program.Wire)
    else ok sign
  let s1 := alloc.vec.Vec.deref x
  let s2 := alloc.vec.Vec.deref v
  let ((shown, top), self7) ←
    tables.levers.adders batch.Builder.Insts.FrazilTablesLeversLanesPublicWire
      self6 s1 s2 first
  let (l, self8) ← batch.Builder.lift self7 above lanes
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ l ] : Array batch.Lift
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i5 := alloc.vec.Vec.len top
  let (self9, lifts) ←
    batch.levers.Builder.added_loop { start := 1#usize, «end» := i5 } self8
      lanes above ret
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lifts)
  let (ready, self10, s4) ← batch.Builder.under self9 top none s3 0#usize
  let lifts1 := deref_mut_back s4
  ok ((lifts1, ready), self10, { pieces := v, shown })

/-- [frazil::batch::levers::{frazil::batch::Builder}::either]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.either
  (self : batch.Builder) (p : profile.Profile) (p1 : (Bool × Std.Usize))
  (lanes : Std.Usize) (without : Std.U64) (out : batch.levers.Added) :
  Result (((alloc.vec.Vec batch.Lift) × Std.Usize) × batch.Builder ×
    batch.levers.Added)
  := do
  let (short, a) := p1
  let b ← levers.Profile.pulls p levers.ADDERS
  if b
  then
    if short
    then batch.levers.Builder.squared self p p1 lanes without out
    else batch.levers.Builder.added self p a lanes without out
  else batch.levers.Builder.squared self p p1 lanes without out

/-- [frazil::batch::levers::{frazil::batch::Builder}::levered]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Builder.levered
  (self : batch.Builder) (p : profile.Profile) (short : Bool)
  (count : Std.Usize) (without : Std.U64) :
  Result (batch.Nonces × batch.Builder)
  := do
  let a ← batch.levers.Added.Insts.CoreDefaultDefault.default
  let a1 ← batch.levers.Added.Insts.CoreDefaultDefault.default
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← i * count
  let (a2, index_mut_back) ←
    Array.index_mut_usize (Array.make 2#usize [ a, a1 ]) 0#usize
  let ((first, early), self1, a3) ←
    batch.levers.Builder.either self p (short, 0#usize) i1 without a2
  let i2 ← Array.index_usize profile.PLACES 1#usize
  let i3 ← i2 * count
  let added := index_mut_back a3
  let (a4, index_mut_back1) ← Array.index_mut_usize added 1#usize
  let ((second, late), self2, a5) ←
    batch.levers.Builder.either self1 p (short, 1#usize) i3 without a4
  let i4 ← profile.Profile.ring p 0#usize
  let i5 ← profile.BOTH * count
  let i6 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize early late
  let (x, p1) ←
    seed_engine.program.Program.given self2.program (seed_engine.program.Ring.Z
      i4) i5 i6 0#u32
  let (key1, p2) ←
    seed_engine.program.Program.given p1 (seed_engine.program.Ring.Z i4)
      profile.BOTH 0#usize 0#u32
  let i7 ← 256#usize * count
  let (minus, p3) ←
    seed_engine.program.Program.given p2 (seed_engine.program.Ring.Z i4) i7
      0#usize 0#u32
  let (p4, p5) ←
    seed_engine.program.Program.open p3
      {
        products :=
          (alloc.vec.Vec.new
            (seed_engine.program.Wire
            ×
            seed_engine.program.Wire)),
        linear := (some minus),
        star := (some (x, key1))
      } self2.all 0#usize
  let added1 := index_mut_back1 a5
  ok
    ({
       lifts := (Array.make 2#usize [ first, second ]),
       x,
       key := key1,
       minus,
       shown := p4,
       added := added1
     }, { self2 with program := p5 })

/-- [frazil::batch::levers::add_word]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.add_word_loop.body
  (word : Std.U64) (weight : Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← word >>> i
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← lift (core.num.U64.wrapping_mul i3 weight)
    let i5 ← lift (core.num.U64.wrapping_add i1 i4)
    let s ← Slice.update «to» i i5
    ok (cont (iter1, s))

/-- [frazil::batch::levers::add_word]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.add_word_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (word : Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.levers.add_word_loop.body word weight iter1 to1)
    (iter, «to»)

/-- [frazil::batch::levers::add_word]:
    Source: 'frazil/src/batch/levers.rs' -/
@[reducible]
def _root_.frazil.batch.levers.add_word
  («to» : Slice Std.U64) (word : Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  batch.levers.add_word_loop { start := 0#usize, «end» := 64#usize } «to» word
    weight

/-- [frazil::batch::levers::add_bits]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.add_bits_loop.body
  (bits : Slice Std.U64) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some k =>
    let i ← 64#usize * k
    let i1 ← 64#usize * k
    let i2 ← i1 + 64#usize
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) «to»
        { start := i, «end» := i2 }
    let i3 ← Slice.index_usize bits k
    let s1 ← batch.levers.add_word s i3 weight
    let to1 := index_mut_back s1
    ok (cont (iter1, to1))

/-- [frazil::batch::levers::add_bits]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.add_bits_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (bits : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.levers.add_bits_loop.body bits weight iter1 to1)
    (iter, «to»)

/-- [frazil::batch::levers::add_bits]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.add_bits
  («to» : Slice Std.U64) (bits : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  let b ← core.num.Usize.is_multiple_of i 64#usize
  massert b
  let i1 := Slice.len «to»
  let i2 ← i1 / 64#usize
  batch.levers.add_bits_loop { start := 0#usize, «end» := i2 } «to» bits weight

/-- [frazil::batch::levers::add_fixed]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.add_fixed_loop.body
  (value : Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← lift (core.num.U64.wrapping_add i1 value)
    let s ← Slice.update «to» i i2
    ok (cont (iter1, s))

/-- [frazil::batch::levers::add_fixed]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.add_fixed_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (value : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.levers.add_fixed_loop.body value iter1 to1)
    (iter, «to»)

/-- [frazil::batch::levers::add_fixed]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.add_fixed
  («to» : Slice Std.U64) (value : Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len «to»
  batch.levers.add_fixed_loop { start := 0#usize, «end» := i } «to» value

/-- [frazil::batch::levers::add_planes]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.add_planes_loop.body
  (bits : Slice Std.U64) (weight : Array Std.U64 8#usize) (factor : Std.U64)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i ← count * c
    let i1 ← c + 1#usize
    let i2 ← count * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) «to»
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize weight c
    let i4 ← lift (core.num.U64.wrapping_mul i3 factor)
    let s1 ← batch.levers.add_bits s bits i4
    let to1 := index_mut_back s1
    ok (cont (iter1, to1))

/-- [frazil::batch::levers::add_planes]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.add_planes_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (bits : Slice Std.U64) (weight : Array Std.U64 8#usize) (factor : Std.U64)
  (count : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.levers.add_planes_loop.body bits weight factor
      count iter1 to1)
    (iter, «to»)

/-- [frazil::batch::levers::add_planes]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.add_planes
  («to» : Slice Std.U64) (bits : Slice Std.U64) (m : Std.Usize)
  (weight : Array Std.U64 8#usize) (factor : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  let count ← i / m
  batch.levers.add_planes_loop { start := 0#usize, «end» := m } «to» bits
    weight factor count

/-- [frazil::batch::levers::sub_pieces]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.sub_pieces_loop.body
  (run : seed_engine.run.Run) (p : profile.Profile) (me : Std.Usize)
  (slot : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  (factor : Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some k =>
    let i ← k % p.n
    if i != me
    then
      let s ← profile.Profile.small p
      let i1 ← k % p.n
      let i2 ← 1#u32 <<< i1
      let i3 ← lift (UScalar.cast .U8 me)
      let i4 ← i3 + 1#u8
      let i5 ← profile.Profile.slot p slot
      let weight ← seed_engine.gr.phi s i2 i4 i5
      let i6 ← k / p.n
      let i7 ← factor <<< i6
      let factor1 ← core.num.U64.wrapping_neg i7
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Wire) v k
      let s1 ← seed_engine.run.Run.known_bits run w
      let s2 ← profile.Profile.small p
      let to1 ← batch.levers.add_planes «to» s1 s2.m weight factor1
      ok (cont (iter1, to1))
    else ok (cont (iter1, «to»))

/-- [frazil::batch::levers::sub_pieces]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.sub_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (p : profile.Profile) (me : Std.Usize) (slot : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (factor : Std.U64)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.levers.sub_pieces_loop.body run p me slot v
      factor iter1 to1)
    (iter, «to»)

/-- [frazil::batch::levers::sub_pieces]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.sub_pieces
  (run : seed_engine.run.Run) (p : profile.Profile)
  (p1 : (Std.Usize × Std.Usize)) (x : batch.levers.Added) (factor : Std.U64)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (me, slot) := p1
  let i := alloc.vec.Vec.len x.pieces
  batch.levers.sub_pieces_loop { start := 0#usize, «end» := i } run p me slot
    x.pieces factor «to»

/-- [frazil::batch::add_low]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.add_low_loop.body
  (drawn : Slice Std.U64) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← Slice.index_usize drawn i
    let i3 ← lift (core.num.U64.wrapping_mul i2 weight)
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [frazil::batch::add_low]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.add_low_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (drawn : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.add_low_loop.body drawn weight iter1 to1)
    (iter, «to»)

/-- [frazil::batch::add_low]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.add_low
  («to» : Slice Std.U64) (drawn : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  batch.add_low_loop { start := 0#usize, «end» := i } «to» drawn weight

/-- [frazil::batch::add]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.add
  (run : seed_engine.run.Run) (lift1 : batch.Lift) (weight : Std.U64)
  («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let drawn ← seed_engine.run.Run.wide run lift1.drawn
  match lift1.square with
  | none =>
    let to1 ← batch.add_low «to» drawn weight
    ok (core.result.Result.Ok (), to1)
  | some square =>
    match lift1.kept with
    | none =>
      let s ← seed_engine.run.Run.public_wide run square
      seed_engine.lifts.add «to» drawn s none weight
    | some reply =>
      let s ← seed_engine.run.Run.public_wide run square
      let s1 ← seed_engine.run.Run.public_bits run reply
      seed_engine.lifts.add «to» drawn s (some s1) weight

/-- [frazil::batch::add_after]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.add_after
  (before : core.result.Result Unit seed_engine.Abort)
  (run : seed_engine.run.Run) (lift1 : batch.Lift) (weight : Std.U64)
  («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    batch.add run lift1 weight «to»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, «to»)

/-- [frazil::batch::levers::add_sum]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.add_sum_loop0.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec seed_engine.program.Public)
  (factor : Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) «to»
        { «end» := count }
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) v i
    let s1 ← seed_engine.run.Run.public_bits run p
    let i1 ← factor <<< i
    let s2 ← batch.levers.add_bits s s1 i1
    let to1 := index_mut_back s2
    ok (cont (iter1, to1))

/-- [frazil::batch::levers::add_sum]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.add_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Public) (factor : Std.U64)
  («to» : Slice Std.U64) (count : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.levers.add_sum_loop0.body run v factor count
      iter1 to1)
    (iter, «to»)

/-- [frazil::batch::levers::add_sum]: loop body 1:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.add_sum_loop1.body
  (run : seed_engine.run.Run) (top : Slice batch.Lift) (above : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, «to»))
  | some i =>
    let l ← Slice.index_usize top i
    let above1 ← if i = 0#usize
                 then ok above
                 else 2#u64 * above
    let (result1, to1) ← batch.add_after result run l above1 «to»
    ok (cont (iter1, to1, result1))

/-- [frazil::batch::levers::add_sum]: loop 1:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.add_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (top : Slice batch.Lift) («to» : Slice Std.U64) (above : Std.U64)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, to1, result1) => batch.levers.add_sum_loop1.body run top above
      iter1 to1 result1)
    (iter, «to», result)

/-- [frazil::batch::levers::add_sum]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.add_sum
  (run : seed_engine.run.Run) (x : batch.levers.Added) (top : Slice batch.Lift)
  (m : Std.Usize) (factor : Std.U64) («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let i := Slice.len «to»
  let count ← i / m
  let i1 := alloc.vec.Vec.len x.shown
  let above ← factor <<< i1
  let i2 := alloc.vec.Vec.len x.shown
  let to1 ←
    batch.levers.add_sum_loop0 { start := 0#usize, «end» := i2 } run 
      x.shown factor «to» count
  let i3 := Slice.len top
  batch.levers.add_sum_loop1 { start := 0#usize, «end» := i3 } run top to1
    above (core.result.Result.Ok ())

/-- [frazil::batch::add_number]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.add_number_loop.body
  (run : seed_engine.run.Run) (bits : Slice batch.Lift) (factor : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, «to»))
  | some i =>
    let l ← Slice.index_usize bits i
    let i1 ← 1#u64 <<< i
    let i2 ← lift (core.num.U64.wrapping_mul factor i1)
    let (result1, to1) ← batch.add_after result run l i2 «to»
    ok (cont (iter1, to1, result1))

/-- [frazil::batch::add_number]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.add_number_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (bits : Slice batch.Lift) (factor : Std.U64) («to» : Slice Std.U64)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, to1, result1) => batch.add_number_loop.body run bits factor
      iter1 to1 result1)
    (iter, «to», result)

/-- [frazil::batch::add_number]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.add_number
  (run : seed_engine.run.Run) (bits : Slice batch.Lift) (factor : Std.U64)
  («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let i := Slice.len bits
  batch.add_number_loop { start := 0#usize, «end» := i } run bits factor «to»
    (core.result.Result.Ok ())

/-- [frazil::batch::levers::form]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.form
  (run : seed_engine.run.Run) (p : profile.Profile)
  («at» : (Std.Usize × Std.Usize)) (p1 : (batch.Nonces × Std.Usize))
  («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let (n, a) := p1
  let b ← levers.Profile.pulls p levers.HALF
  let half ← lift (UScalar.cast_fromBool .U64 b)
  let w ← batch.levers.width a
  let s ← profile.Profile.small p
  let i := Slice.len «to»
  let count ← i / s.m
  let factor ← 1#u64 + half
  let a1 ← Array.index_usize n.added a
  let b1 ← alloc.vec.Vec.is_empty Global a1.shown
  if b1
  then
    let v ← Array.index_usize n.lifts a
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        batch.Lift) v { «end» := w }
    let (r, to1) ← batch.add_number run s1 factor «to»
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v1 ← Array.index_usize n.lifts a
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Lift)
          v1 w
      let i1 ← 1#u64 - half
      let i2 ← factor <<< w
      let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
      let (r1, to2) ← batch.add run l i3 to1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (s2, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) to2
            { «end» := count }
        let s3 ← batch.levers.add_fixed s2 half
        let to3 := index_mut_back s3
        ok (core.result.Result.Ok (), to3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, to2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, to1)
  else
    let a2 ← Array.index_usize n.added a
    let v ← Array.index_usize n.lifts a
    let s1 := alloc.vec.Vec.deref v
    let (r, to1) ← batch.levers.add_sum run a2 s1 s.m factor «to»
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a3 ← Array.index_usize n.added a
      let to2 ← batch.levers.sub_pieces run p «at» a3 factor to1
      let (s2, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) to2
          { «end» := count }
      let i1 ← factor <<< w
      let i2 ← lift (core.num.U64.wrapping_sub half i1)
      let s3 ← batch.levers.add_fixed s2 i2
      let to3 := index_mut_back s3
      ok (core.result.Result.Ok (), to3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, to1)

/-- [frazil::batch::levers::by_group]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.by_group_loop.body
  (x : Slice Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let plane ← k / count
    let lane ← k % count
    let i ← count * plane
    let i1 ← count / tables.levers.GROUP
    let i2 ← lane % tables.levers.GROUP
    let i3 ← i1 * i2
    let i4 ← i + i3
    let i5 ← lane / tables.levers.GROUP
    let i6 ← i4 + i5
    let i7 ← Slice.index_usize x i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out k
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [frazil::batch::levers::by_group]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.by_group_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (count : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.levers.by_group_loop.body x count iter1 out1)
    (iter, out)

/-- [frazil::batch::levers::by_group]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.by_group
  (x : Slice Std.U64) (m : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len x
  let count ← i / m
  let i1 := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := Slice.len x
  batch.levers.by_group_loop { start := 0#usize, «end» := i2 } x count out

/-- [frazil::batch::lay]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.lay_loop.body
  (a : Std.Usize) («from» : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «from» i
    let i2 ← i1 <<< a
    let s ← Slice.update «to» i i2
    ok (cont (iter1, s))

/-- [frazil::batch::lay]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.lay_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize)
  («to» : Slice Std.U64) («from» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.lay_loop.body a «from» iter1 to1)
    (iter, «to»)

/-- [frazil::batch::lay]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.lay
  (both : Slice Std.U64) (x : Slice Std.U64) (a : Std.Usize) (k : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i ← profile.BOTH * k
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let i2 ← a * i1
  let i3 ← i + i2
  let («to», index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) both
      { start := i3 }
  let i4 ← Array.index_usize profile.PLACES a
  let i5 ← i4 * k
  let «from» ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
      { start := i5 }
  let i6 ← Array.index_usize profile.PLACES a
  let to1 ← batch.lay_loop { start := 0#usize, «end» := i6 } a «to» «from»
  ok (index_mut_back to1)

/-- [frazil::batch::joined]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.joined_loop.body
  (first : Slice Std.U64) (second : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (both : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut both)
    let s1 ← batch.lay s first 0#usize k
    let both1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut both1)
    let s3 ← batch.lay s2 second 1#usize k
    let both2 := deref_mut_back1 s3
    ok (cont (iter1, both2))

/-- [frazil::batch::joined]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.joined_loop
  (iter : core.ops.range.Range Std.Usize) (first : Slice Std.U64)
  (second : Slice Std.U64) (both : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, both1) => batch.joined_loop.body first second iter1 both1)
    (iter, both)

/-- [frazil::batch::joined]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.joined
  (first : Slice Std.U64) (second : Slice Std.U64) (runs : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← runs * profile.BOTH
  let both ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  batch.joined_loop { start := 0#usize, «end» := runs } first second both

/-- [frazil::batch::levers::{frazil::batch::Batch}::form_levered]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Batch.form_levered
  (self : batch.Batch) (p : profile.Profile) (me : Std.Usize) (s : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let s1 ← profile.Profile.small p
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
      self.layout.nonces s
  let p1 ← seed_engine.run.Run.impl.plan self.run
  let i ← seed_engine.program.Plan.count p1 n.minus
  let i1 ← i / 256#usize
  let runs ← s1.m * i1
  let i2 ← Array.index_usize profile.PLACES 0#usize
  let i3 ← runs * i2
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let first ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i4 ← Array.index_usize profile.PLACES 1#usize
  let i5 ← runs * i4
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
  let second ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) first
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (r, s3) ← batch.levers.form self.run p (me, s) (n, 0#usize) s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (v3, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) second
    let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
    let (r1, s5) ← batch.levers.form self.run p (me, s) (n, 1#usize) s4
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b ← levers.Profile.pulls p levers.SHARED
      let (o, first1, second1) ←
        if b
        then
          do
          let (b1, z, z1) ←
            if self.order.short
            then
              let v4 := deref_mut_back3 s5
              let second2 := deref_mut_back2 v4
              let v5 := deref_mut_back1 s3
              let first2 := deref_mut_back v5
              ok (true, first2, second2)
            else
              do
              let i6 ← rule.GROUPS
              let b2 ← rule.holds self.without i6
              let (z2, z3) ←
                if b2
                then
                  do
                  let v4 := deref_mut_back1 s3
                  let first2 := deref_mut_back v4
                  let v5 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U64.Insts.ZeroizeDefaultIsZeroes)) first2
                  let s6 := alloc.vec.Vec.deref v5
                  let v6 ← batch.levers.by_group s6 s1.m
                  let first3 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U64.Insts.ZeroizeDefaultIsZeroes)) v6
                  let v7 := deref_mut_back3 s5
                  let second2 := deref_mut_back2 v7
                  let v8 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U64.Insts.ZeroizeDefaultIsZeroes)) second2
                  let s7 := alloc.vec.Vec.deref v8
                  let v9 ← batch.levers.by_group s7 s1.m
                  let second3 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U64.Insts.ZeroizeDefaultIsZeroes)) v9
                  ok (first3, second3)
                else
                  let v4 := deref_mut_back3 s5
                  let second2 := deref_mut_back2 v4
                  let v5 := deref_mut_back1 s3
                  let first2 := deref_mut_back v5
                  ok (first2, second2)
              ok (false, z2, z3)
          ok ({ self.order with short := b1 }, z, z1)
        else
          let v4 := deref_mut_back3 s5
          let second2 := deref_mut_back2 v4
          let v5 := deref_mut_back1 s3
          let first2 := deref_mut_back v5
          ok (self.order, first2, second2)
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first1
      let s6 := alloc.vec.Vec.deref v4
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second1
      let s7 := alloc.vec.Vec.deref v5
      let v6 ← batch.joined s6 s7 runs
      let r2 ← seed_engine.run.Run.give_wide self.run n.x v6
      let (v7, deref_mut_back4) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          2#usize (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)))) self.x
      let (v8, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first1
      let (v9, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v8
      let (v10, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second1
      let (v11, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v10
      let v12 ←
        alloc.vec.Vec.push v7 (Array.make 2#usize [ v9, v11 ] : Array
          (alloc.vec.Vec Std.U64) 2#usize)
      let z := deref_mut_back4 v12
      ok (core.result.Result.Ok (),
        { self with run := r2, order := o, x := z })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil::batch::levers::{frazil::batch::Batch}::levered]: loop body 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.levers.Batch.levered_loop.body
  (p : profile.Profile) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × batch.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some s =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let i ← seed_engine.run.Run.impl.done self.run
      let p1 ← seed_engine.run.Run.impl.plan self.run
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          batch.Nonces) self.layout.nonces s
      let i1 ← seed_engine.program.Plan.ready p1 n.x
      if i = i1
      then
        let (result1, self1) ← batch.levers.Batch.form_levered self p me s
        ok (cont (iter1, self1, result1))
      else ok (cont (iter1, self, result))
    else ok (cont (iter1, self, result))

/-- [frazil::batch::levers::{frazil::batch::Batch}::levered]: loop 0:
    Source: 'frazil/src/batch/levers.rs' -/
@[rust_loop]
def _root_.frazil.batch.levers.Batch.levered_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (p : profile.Profile) (me : Std.Usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  loop
    (fun (iter1, self1, result1) => batch.levers.Batch.levered_loop.body p me
      iter1 self1 result1)
    (iter, self, result)

/-- [frazil::batch::levers::{frazil::batch::Batch}::levered]:
    Source: 'frazil/src/batch/levers.rs' -/
def _root_.frazil.batch.levers.Batch.levered
  (self : batch.Batch) (p : profile.Profile) (me : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let i := alloc.vec.Vec.len self.layout.nonces
  batch.levers.Batch.levered_loop { start := 0#usize, «end» := i } self p me
    (core.result.Result.Ok ())

/-- [frazil::batch::STACK]
    Source: 'frazil/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.frazil.batch.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [frazil::batch::{impl core::clone::Clone for frazil::batch::Lift}::clone]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Lift.Insts.CoreCloneClone.clone
  (self : batch.Lift) : Result batch.Lift := do
  ok self

/-- Trait implementation: [frazil::batch::{impl core::clone::Clone for frazil::batch::Lift}]
    Source: 'frazil/src/batch.rs' -/
@[reducible]
def _root_.frazil.batch.Lift.Insts.CoreCloneClone : core.clone.Clone batch.Lift := {
  clone := batch.Lift.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::batch::{impl core::marker::Copy for frazil::batch::Lift}]
    Source: 'frazil/src/batch.rs' -/
@[reducible]
def _root_.frazil.batch.Lift.Insts.CoreMarkerCopy : core.marker.Copy batch.Lift := {
  cloneInst := batch.Lift.Insts.CoreCloneClone
}

/-- [frazil::batch::{frazil::batch::Builder}::part]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.part
  (self : batch.Builder) (p : profile.Profile) (short : Bool) (a : Std.Usize)
  (lanes : Std.Usize) (sign : Std.Usize) :
  Result (((alloc.vec.Vec batch.Lift) × Std.Usize) × batch.Builder)
  := do
  let k ← tables.constants p.row
  let t ← Array.index_usize k.cells a
  let width ← tables.Table.index t
  let t1 ← Array.index_usize k.cells a
  let i ← width + t1.bits
  let (fair, self1) ← batch.Builder.bits self i lanes
  let i1 ← profile.Profile.ring p a
  let (lifts, self2) ← batch.Builder.lifts self1 i1 width lanes
  let i2 ← profile.Profile.ring p a
  let i3 ← i2 - sign
  let (l, self3) ← batch.Builder.lift self2 i3 lanes
  let lifts1 ← alloc.vec.Vec.push lifts l
  let s := alloc.vec.Vec.deref fair
  let (sums, self4) ← batch.Builder.magnitude self3 p short a s
  let l1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Lift)
      lifts1 width
  let (sign1, p1) ← seed_engine.program.Program.low self4.program l1.drawn
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lifts1)
  let (ready, self5, s2) ←
    batch.Builder.under { self4 with program := p1 } sums (some sign1) s1
      0#usize
  let lifts2 := deref_mut_back s2
  ok ((lifts2, ready), self5)

/-- [frazil::batch::{frazil::batch::Builder}::nonces]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.nonces
  (self : batch.Builder) (p : profile.Profile) (short : Bool)
  (count : Std.Usize) (sign : Std.Usize) :
  Result (batch.Nonces × batch.Builder)
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← i * count
  let ((first, early), self1) ← batch.Builder.part self p short 0#usize i1 sign
  let i2 ← Array.index_usize profile.PLACES 1#usize
  let i3 ← i2 * count
  let ((second, late), self2) ←
    batch.Builder.part self1 p short 1#usize i3 sign
  let i4 ← profile.Profile.ring p 0#usize
  let i5 ← profile.BOTH * count
  let i6 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize early late
  let (x, p1) ←
    seed_engine.program.Program.given self2.program (seed_engine.program.Ring.Z
      i4) i5 i6 0#u32
  let (key1, p2) ←
    seed_engine.program.Program.given p1 (seed_engine.program.Ring.Z i4)
      profile.BOTH 0#usize 0#u32
  let i7 ← 256#usize * count
  let (minus, p3) ←
    seed_engine.program.Program.given p2 (seed_engine.program.Ring.Z i4) i7
      0#usize 0#u32
  let (p4, p5) ←
    seed_engine.program.Program.open p3
      {
        products :=
          (alloc.vec.Vec.new
            (seed_engine.program.Wire
            ×
            seed_engine.program.Wire)),
        linear := (some minus),
        star := (some (x, key1))
      } self2.all 0#usize
  let a ←
    core.default.DefaultArray.default 2#usize
      batch.levers.Added.Insts.CoreDefaultDefault
  ok
    ({
       lifts := (Array.make 2#usize [ first, second ]),
       x,
       key := key1,
       minus,
       shown := p4,
       added := a
     }, { self2 with program := p5 })

/-- [frazil::batch::{frazil::batch::Builder}::digit]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.digit
  (self : batch.Builder) (p : profile.Profile) (d : Std.Usize)
  (lanes : Std.Usize) (low : Slice batch.Lift) («at» : Std.Usize) :
  Result (Std.Usize × batch.Builder × (Slice batch.Lift))
  := do
  let k ← tables.constants p.row
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice tables.Table)
      k.digits d
  let width ← tables.Table.index t
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice tables.Table)
      k.digits d
  let i ← width + t1.bits
  let (bits, self1) ← batch.Builder.bits self i lanes
  let t2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice tables.Table)
      k.digits d
  let v ← tables.digits width
  let s := alloc.vec.Vec.deref v
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.program.Wire) bits { «end» := width }
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.program.Wire) bits { start := width }
  let (sums, self2) ←
    tables.alias batch.Builder.Insts.FrazilTablesGatesWire self1 t2 s s1 s2
  batch.Builder.under self2 sums none low «at»

/-- [frazil::batch::{frazil::batch::Builder}::digits]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Builder.digits_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (lanes : Std.Usize)
  (v : alloc.vec.Vec tables.Table) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder) (low : Slice batch.Lift) (ready : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (Slice batch.Lift) × Std.Usize × Std.Usize) (Std.Usize × batch.Builder ×
    (Slice batch.Lift)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, self, low))
  | some d =>
    let (i10, self1, low1) ←
      batch.Builder.digit self
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } d lanes low «at»
    let ready1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize ready i10
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice tables.Table)
        v d
    let i11 ← tables.Table.index t
    let at1 ← «at» + i11
    ok (cont (iter1, self1, low1, ready1, at1))

/-- [frazil::batch::{frazil::batch::Builder}::digits]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Builder.digits_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (lanes : Std.Usize)
  (low : Slice batch.Lift) (v : alloc.vec.Vec tables.Table) (ready : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.Usize × batch.Builder × (Slice batch.Lift))
  := do
  loop
    (fun (iter1, self1, low1, ready1, at1) => batch.Builder.digits_loop.body f
      i i1 i2 i3 a i4 r i5 i6 b s i7 i8 b1 g i9 lanes v iter1 self1 low1 ready1
      at1)
    (iter, self, low, ready, «at»)

/-- [frazil::batch::{frazil::batch::Builder}::digits]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.digits
  (self : batch.Builder) (p : profile.Profile) (lanes : Std.Usize)
  (low : Slice batch.Lift) :
  Result (Std.Usize × batch.Builder × (Slice batch.Lift))
  := do
  let k ← tables.constants p.row
  let i := alloc.vec.Vec.len k.digits
  batch.Builder.digits_loop { start := 0#usize, «end» := i } self p.form 
    p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late 
    p.seeds p.cheaters p.signers p.firm p.guards p.levers lanes low k.digits
    0#usize 1#usize

/-- [frazil::batch::{frazil::batch::Builder}::verdicts]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Builder.verdicts_loop0.body
  (circle : Slice batch.Lift) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Builder) (cell : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (batch.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cell))
  | some i =>
    let l ← Slice.index_usize circle i
    let (w, p) ← seed_engine.program.Program.low self.program l.drawn
    let cell1 ← alloc.vec.Vec.push cell w
    ok (cont (iter1, { self with program := p }, cell1))

/-- [frazil::batch::{frazil::batch::Builder}::verdicts]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Builder.verdicts_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (circle : Slice batch.Lift) (cell : alloc.vec.Vec seed_engine.program.Wire) :
  Result (batch.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, self1, cell1) => batch.Builder.verdicts_loop0.body circle
      iter1 self1 cell1)
    (iter, self, cell)

/-- [frazil::batch::{frazil::batch::Builder}::verdicts]: loop body 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Builder.verdicts_loop1.body
  (verdicts : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder)
    batch.Builder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) verdicts j
    let p ← seed_engine.program.Program.output self.program w
    ok (cont (iter1, { self with program := p }))

/-- [frazil::batch::{frazil::batch::Builder}::verdicts]: loop 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Builder.verdicts_loop1
  (iter : core.ops.range.Range Std.Usize) (self : batch.Builder)
  (verdicts : alloc.vec.Vec seed_engine.program.Wire) :
  Result batch.Builder
  := do
  loop
    (fun (iter1, self1) => batch.Builder.verdicts_loop1.body verdicts iter1
      self1)
    (iter, self)

/-- [frazil::batch::{frazil::batch::Builder}::verdicts]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.verdicts
  (self : batch.Builder) (p : profile.Profile) (lanes : Std.Usize)
  (circle : Slice batch.Lift) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × batch.Builder)
  := do
  let k ← tables.constants p.row
  let cells ← profile.Profile.cell_bits p
  let i ← cells + 44#usize
  let (bits, self1) ← batch.Builder.bits self i lanes
  let i1 ← profile.CIRCLE - cells
  let (self2, cell) ←
    batch.Builder.verdicts_loop0 { start := i1, «end» := profile.CIRCLE } self1
      circle (alloc.vec.Vec.new seed_engine.program.Wire)
  let i2 ← profile.Profile.ahead p
  let s := alloc.vec.Vec.deref cell
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.program.Wire) bits { «end» := cells }
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.program.Wire) bits { start := cells }
  let (verdicts, self3) ←
    tables.verdicts batch.Builder.Insts.FrazilTablesGatesWire self2 k.top i2 s
      (s1, s2)
  let b ← profile.Profile.fixed p
  let i3 ← if b
           then ok 0#usize
           else ok (alloc.vec.Vec.len verdicts)
  let self4 ←
    batch.Builder.verdicts_loop1 { start := 0#usize, «end» := i3 } self3
      verdicts
  ok (verdicts, self4)

/-- [frazil::batch::{frazil::batch::Builder}::kits]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.kits
  (self : batch.Builder) (p : profile.Profile) (lanes : Std.Usize)
  (panel : Std.U32) :
  Result (batch.Kits × batch.Builder)
  := do
  let (circle, self1) ←
    batch.Builder.lifts self profile.CIRCLE profile.CIRCLE lanes
  let i ← profile.Profile.cell_bits p
  let i1 ← profile.CIRCLE - i
  let (low, self2) ← batch.Builder.lifts self1 profile.CIRCLE i1 lanes
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut low)
  let (ready, self3, s1) ← batch.Builder.digits self2 p lanes s
  let (covered, p1) ←
    seed_engine.program.Program.given self3.program (seed_engine.program.Ring.Z
      profile.CIRCLE) lanes ready 0#u32
  let f ← seed_engine.program.Form.impl.linear covered
  let (shown, p2) ← seed_engine.program.Program.open p1 f panel 0#usize
  let s2 := alloc.vec.Vec.deref circle
  let (verdicts, self4) ←
    batch.Builder.verdicts { self3 with program := p2 } p lanes s2
  let low1 := deref_mut_back s1
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
      seed_engine.program.Public) self4.opened
  ok ({ circle, low := low1, covered, shown, verdicts, opened := v },
    { self4 with opened := v1 })

/-- [frazil::batch::{frazil::batch::Builder}::slot]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.slot
  (self : batch.Builder) (p : profile.Profile) (order : items.Order)
  (s : Std.Usize) (without : Std.U64) (out : batch.Layout) :
  Result (batch.Builder × batch.Layout)
  := do
  let kits ← items.Order.made_kits order p
  let p1 ← seed_engine.program.Program.turn_to self.program s
  let (self1, p2, out1) ←
    if s < order.attempts
    then
      do
      let i ← rule.SIGN
      let b ← rule.holds without i
      let sign ← if b
                 then ok 0#usize
                 else ok 5#usize
      let b1 ← levers.Profile.pulls p levers.DRAWS
      if b1
      then
        let i1 ← items.in_slot order.attempts p.slots s
        let (n, self2) ←
          batch.levers.Builder.levered { self with program := p1 } p
            order.short i1 without
        let v ← alloc.vec.Vec.push out.nonces n
        ok (self2, p, { out with nonces := v })
      else
        let i1 ← items.in_slot order.attempts p.slots s
        let (n, self2) ←
          batch.Builder.nonces { self with program := p1 } p order.short i1
            sign
        let v ← alloc.vec.Vec.push out.nonces n
        ok (self2, p, { out with nonces := v })
    else ok ({ self with program := p1 }, p, out)
  if s < kits
  then
    let (self2, panel) ←
      if p2.slots > 1#usize
      then ok (self1, self1.all)
      else
        do
        let i ← p2.f + 1#usize
        let panel1 ← profile.Profile.arc p2 0#usize i
        ok (self1, panel1)
    let panel1 ← sealed.widened p2 panel without
    let i ← items.in_slot kits p2.slots s
    let (k, self3) ← batch.Builder.kits self2 p2 i panel1
    let v ← alloc.vec.Vec.push out1.kits k
    ok (self3, { out1 with kits := v })
  else ok (self1, out1)

/-- [frazil::batch::{frazil::batch::Builder}::gamma]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Builder.gamma
  (self : batch.Builder) (p : profile.Profile) (turn : Std.Usize)
  (y : Std.Usize) :
  Result ((seed_engine.program.Wire × seed_engine.program.Public) ×
    batch.Builder)
  := do
  let (gap, p1) ←
    seed_engine.program.Program.given self.program
      seed_engine.program.Ring.Large profile.GAMMA 0#usize 0#u32
  let i ← turn + p.f
  let i1 ← i + 1#usize
  let i2 ← profile.Profile.second_senders p
  let i3 ← y * i2
  let i4 ← i1 + i3
  let i5 ← profile.Profile.second_senders p
  let panel ← profile.Profile.arc p i4 i5
  let f ← seed_engine.program.Form.impl.linear gap
  let (p2, p3) ← seed_engine.program.Program.open p1 f panel 0#usize
  ok ((gap, p2), { self with program := p3 })

/-- [frazil::batch::{frazil::batch::Layout}::new]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Layout.new_loop0.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (order : items.Order) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (c : batch.Builder)
  (out : batch.Layout) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    batch.Layout) (batch.Builder × batch.Layout))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some s1 =>
    let (c1, out1) ←
      batch.Builder.slot c
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } order s1 without out
    ok (cont (iter1, c1, out1))

/-- [frazil::batch::{frazil::batch::Layout}::new]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Layout.new_loop0
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (order : items.Order) (without : Std.U64) (c : batch.Builder)
  (out : batch.Layout) :
  Result (batch.Builder × batch.Layout)
  := do
  loop
    (fun (iter1, c1, out1) => batch.Layout.new_loop0.body f i i1 i2 i3 a i4 r
      i5 i6 b s i7 i8 b1 g i9 order without iter1 c1 out1)
    (iter, c, out)

/-- [frazil::batch::{frazil::batch::Layout}::new]: loop body 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Layout.new_loop1.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (order : items.Order)
  (iter : core.ops.range.Range Std.Usize) (c : batch.Builder)
  (out : batch.Layout) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    batch.Layout) (batch.Builder × batch.Layout))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some y =>
    let (p, c1) ←
      batch.Builder.gamma c
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } order.turn y
    let v ← alloc.vec.Vec.push out.gammas p
    ok (cont (iter1, c1, { out with gammas := v }))

/-- [frazil::batch::{frazil::batch::Layout}::new]: loop 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Layout.new_loop1
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (order : items.Order) (c : batch.Builder) (out : batch.Layout) :
  Result (batch.Builder × batch.Layout)
  := do
  loop
    (fun (iter1, c1, out1) => batch.Layout.new_loop1.body f i i1 i2 i3 a i4 r
      i5 i6 b s i7 i8 b1 g i9 order iter1 c1 out1)
    (iter, c, out)

/-- [frazil::batch::{frazil::batch::Layout}::new]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Layout.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (order : items.Order)
  (without : Std.U64) :
  Result (core.result.Result (batch.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let row ← profile.Profile.valid p
  if row && (¬ p.firm)
  then
    let b ← profile.Profile.fits p terms
    if b
    then
      let b1 ← items.Order.fits order p
      if b1
      then
        let all ← profile.Profile.all p
        let spread ← profile.Profile.spreads p
        let (order1, wide) ←
          if spread
          then
            do
            let i ← 2#usize * p.f
            let i1 ← i + 1#usize
            let wide1 ← profile.Profile.arc p order.turn i1
            ok (order, wide1)
          else ok (order, all)
        let (order2, i) ←
          if spread
          then
            do
            let i1 ← 2#usize * p.f
            let i2 ← order1.turn + i1
            let i3 ← i2 + 1#usize
            ok (order1, i3)
          else ok (order1, 0#usize)
        let i1 ← p.f + 1#usize
        let narrow ← profile.Profile.arc p i i1
        let narrow1 ← sealed.guards p narrow without
        let b2 ← profile.Profile.folds p
        let p1 ←
          profile.Profile.program p terms
            {
              preparers := all,
              outsiders := 0#u32,
              wide,
              narrow := narrow1,
              folds := b2
            }
        let b3 ← profile.Profile.fixed p
        let b4 ← sealed.Profile.sealed p
        let p2 ←
          if b4
          then seed_engine.program.sealed.Program.guard p1 narrow1 false
          else ok p1
        let i2 ← items.Order.made_kits order2 p
        let bits ←
          if i2 > 0#usize
          then ok profile.CIRCLE
          else profile.Profile.ring p 0#usize
        let p3 ← seed_engine.program.Program.check_ring p2 bits
        let p4 ←
          if spread
          then seed_engine.program.parts.Program.in_parts p3
          else ok p3
        let (c, out) ←
          batch.Layout.new_loop0 { start := 0#usize, «end» := p.slots } 
            p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last 
            p.level p.late p.seeds p.cheaters p.signers p.firm p.guards
            p.levers order2 without
            {
              program := p4,
              all,
              fixed := b3,
              opened := (alloc.vec.Vec.new seed_engine.program.Public)
            }
            {
              nonces := (alloc.vec.Vec.new batch.Nonces),
              kits := (alloc.vec.Vec.new batch.Kits),
              gammas :=
                (alloc.vec.Vec.new
                  (seed_engine.program.Wire
                  ×
                  seed_engine.program.Public))
            }
        let b5 ←
          profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
        let (order3, gammas) ←
          if b5
          then ok (order2, order2.attempts)
          else ok (order2, 0#usize)
        let (c1, out1) ←
          batch.Layout.new_loop1 { start := 0#usize, «end» := gammas } 
            p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last 
            p.level p.late p.seeds p.cheaters p.signers p.firm p.guards
            p.levers order3 c out
        let r ← seed_engine.program.Program.finish c1.program
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (out1, val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (batch.Layout × seed_engine.program.Plan) (core.convert.FromSame
            seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::batch::plan]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.plan
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (order : items.Order)
  :
  Result (core.result.Result seed_engine.program.Plan seed_engine.Abort)
  := do
  let r ← batch.Layout.new p terms order 0#u64
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, p1) := val
    ok (core.result.Result.Ok p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      seed_engine.program.Plan (core.convert.FromSame seed_engine.Abort)
      residual

/-- [frazil::batch::add_place]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.add_place
  (run : seed_engine.run.Run) (lifts : Slice batch.Lift) («to» : Slice Std.U64)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let i := Slice.len lifts
  let width ← i - 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      batch.Lift) lifts { «end» := width }
  let (r, to1) ← batch.add_number run s 1#u64 «to»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let l ← Slice.index_usize lifts width
    let i1 ← 1#u64 <<< width
    let i2 ← lift (core.num.U64.wrapping_sub 1#u64 i1)
    batch.add run l i2 to1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, to1)

/-- [frazil::batch::any_odd]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.any_odd_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize x k
    let i1 ← lift (i &&& 1#u64)
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [frazil::batch::any_odd]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.any_odd_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => batch.any_odd_loop.body x iter1 out1)
    (iter, out)

/-- [frazil::batch::any_odd]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.any_odd (x : Slice Std.U64) : Result Std.U64 := do
  let i := Slice.len x
  batch.any_odd_loop { start := 0#usize, «end» := i } x 0#u64

/-- [frazil::batch::odd_square]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.odd_square
  (run : seed_engine.run.Run) (lift1 : batch.Lift) : Result Std.U64 := do
  match lift1.square with
  | none => ok 0#u64
  | some square =>
    let s ← seed_engine.run.Run.public_wide run square
    batch.any_odd s

/-- [frazil::batch::odd]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.odd_loop.body
  (run : seed_engine.run.Run) (lifts : Slice batch.Lift)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize lifts i
    let i1 ← batch.odd_square run l
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [frazil::batch::odd]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.odd_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (lifts : Slice batch.Lift) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => batch.odd_loop.body run lifts iter1 out1)
    (iter, out)

/-- [frazil::batch::odd]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.odd
  (run : seed_engine.run.Run) (lifts : Slice batch.Lift) : Result Bool := do
  let i := Slice.len lifts
  let out ← batch.odd_loop { start := 0#usize, «end» := i } run lifts 0#u64
  ok (out = 1#u64)

/-- [frazil::batch::minus]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.minus_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← core.num.U64.wrapping_neg i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [frazil::batch::minus]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.minus_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.minus_loop.body x iter1 out1)
    (iter, out)

/-- [frazil::batch::minus]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.minus (x : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len x
  batch.minus_loop { start := 0#usize, «end» := i1 } x out

/-- [frazil::batch::part]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.part_loop.body
  (x : Slice Std.U64) («at» : Std.Usize) (count : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← count * c
    let i1 ← i + «at»
    let i2 ← len * i1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i2 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := len }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
    ok (cont (iter1, out1))

/-- [frazil::batch::part]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.part_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  («at» : Std.Usize) (count : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.part_loop.body x «at» count len iter1 out1)
    (iter, out)

/-- [frazil::batch::part]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.part
  (x : Slice Std.U64) (t : (Std.Usize × Std.Usize × Std.Usize)) (m : Std.Usize)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let («at», count, len) := t
  let i ← m * len
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let out1 ←
    batch.part_loop { start := 0#usize, «end» := m } x «at» count len out
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s1 ← seed_engine.lifts.cut s n
  ok (deref_mut_back s1)

/-- [frazil::batch::gap]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.gap_loop.body
  (b : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← Slice.index_usize b i
    let i3 ← seed_engine.large.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [frazil::batch::gap]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.gap_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.gap_loop.body b iter1 out1)
    (iter, out)

/-- [frazil::batch::gap]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.gap
  (a : Slice Std.U64) (b : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  batch.gap_loop { start := 0#usize, «end» := profile.GAMMA } b out

/-- [frazil::batch::add_scaled]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.add_scaled_loop.body
  (modulus : draw.Modulus) (shown : Slice Std.U64) (under : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← Slice.index_usize shown i
    let i3 ← draw.Modulus.scaled modulus i2 under
    let i4 ← draw.Modulus.add modulus i1 i3
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [frazil::batch::add_scaled]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (modulus : draw.Modulus)
  («to» : Slice Std.U64) (shown : Slice Std.U64) (under : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.add_scaled_loop.body modulus shown under iter1
      to1)
    (iter, «to»)

/-- [frazil::batch::add_scaled]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.add_scaled
  (modulus : draw.Modulus) («to» : Slice Std.U64) (shown : Slice Std.U64)
  (under : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  batch.add_scaled_loop { start := 0#usize, «end» := i } modulus «to» shown
    under

/-- [frazil::batch::point]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.point_loop.body
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len planes
    let i1 ← c * i
    let i2 ← i1 / m
    let i3 ← «at» / 64#usize
    let i4 ← i2 + i3
    let i5 ← Slice.index_usize planes i4
    let i6 ← «at» % 64#usize
    let i7 ← i5 >>> i6
    let i8 ← lift (i7 &&& 1#u64)
    let i9 ← lift (UScalar.cast .U8 i8)
    let i10 ← i9 <<< c
    let out1 ← lift (out ||| i10)
    ok (cont (iter1, out1))

/-- [frazil::batch::point]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.point_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (m : Std.Usize) («at» : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => batch.point_loop.body planes m «at» iter1 out1)
    (iter, out)

/-- [frazil::batch::point]:
    Source: 'frazil/src/batch.rs' -/
@[reducible]
def _root_.frazil.batch.point
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize) :
  Result Std.U8
  := do
  batch.point_loop { start := 0#usize, «end» := m } planes m «at» 0#u8

/-- [frazil::batch::{frazil::batch::Batch}::cover]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.cover
  (self : batch.Batch) (s : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U64)) self.drawn.scaled s
  let s1 := alloc.vec.Vec.deref v
  let v1 ← batch.minus s1
  let covered ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits)
      self.layout.kits s
  let s2 := alloc.vec.Vec.deref k.circle
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) covered
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (r, s4) ← batch.add_number self.run s2 1#u64 s3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits)
        self.layout.kits s
    let s5 := alloc.vec.Vec.deref k1.low
    let v3 := deref_mut_back1 s4
    let covered1 := deref_mut_back v3
    let (v4, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) covered1
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let (r1, s7) ← batch.add_number self.run s5 core.num.U64.MAX s6
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let k2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits)
          self.layout.kits s
      let v5 := deref_mut_back3 s7
      let covered2 := deref_mut_back2 v5
      let (v6, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) covered2
      let (v7, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v6
      let r2 ← seed_engine.run.Run.give_wide self.run k2.covered v7
      ok (core.result.Result.Ok (), { self with run := r2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil::batch::{frazil::batch::Batch}::cover_after]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.cover_after
  (self : batch.Batch) (before : core.result.Result Unit seed_engine.Abort)
  (s : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← seed_engine.run.Run.impl.done self.run
    let p ← seed_engine.run.Run.impl.plan self.run
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits)
        self.layout.kits s
    let i1 ← seed_engine.program.Plan.ready p k.covered
    if i = i1
    then batch.Batch.cover self s
    else ok (core.result.Result.Ok (), self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self)

/-- [frazil::batch::{frazil::batch::Batch}::kits]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.kits_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × batch.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some s =>
    let (result1, self1) ← batch.Batch.cover_after self result s
    ok (cont (iter1, self1, result1))

/-- [frazil::batch::{frazil::batch::Batch}::kits]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.kits_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  loop
    (fun (iter1, self1, result1) => batch.Batch.kits_loop.body iter1 self1
      result1)
    (iter, self, result)

/-- [frazil::batch::{frazil::batch::Batch}::kits]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.kits
  (self : batch.Batch) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let i := alloc.vec.Vec.len self.layout.kits
  batch.Batch.kits_loop { start := 0#usize, «end» := i } self
    (core.result.Result.Ok ())

/-- [frazil::batch::{frazil::batch::Batch}::form_nonces]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.form_nonces
  (self : batch.Batch) (s : Std.Usize) (m : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let p ← seed_engine.run.Run.impl.plan self.run
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
      self.layout.nonces s
  let i ← seed_engine.program.Plan.count p n.minus
  let i1 ← i / 256#usize
  let runs ← m * i1
  let i2 ← Array.index_usize profile.PLACES 0#usize
  let i3 ← runs * i2
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let first ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i4 ← Array.index_usize profile.PLACES 1#usize
  let i5 ← runs * i4
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
  let second ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
      self.layout.nonces s
  let v2 ← Array.index_usize n1.lifts 0#usize
  let s1 := alloc.vec.Vec.deref v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) first
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (r, s3) ← batch.add_place self.run s1 s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
        self.layout.nonces s
    let v4 ← Array.index_usize n2.lifts 1#usize
    let s4 := alloc.vec.Vec.deref v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) second
    let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
    let (r1, s6) ← batch.add_place self.run s4 s5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let n3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          batch.Nonces) self.layout.nonces s
      let v6 := deref_mut_back1 s3
      let first1 := deref_mut_back v6
      let v7 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first1
      let s7 := alloc.vec.Vec.deref v7
      let v8 := deref_mut_back3 s6
      let second1 := deref_mut_back2 v8
      let v9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second1
      let s8 := alloc.vec.Vec.deref v9
      let v10 ← batch.joined s7 s8 runs
      let r2 ← seed_engine.run.Run.give_wide self.run n3.x v10
      let (v11, deref_mut_back4) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          2#usize (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)))) self.x
      let (v12, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first1
      let (v13, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v12
      let (v14, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second1
      let (v15, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v14
      let v16 ←
        alloc.vec.Vec.push v11 (Array.make 2#usize [ v13, v15 ] : Array
          (alloc.vec.Vec Std.U64) 2#usize)
      let z := deref_mut_back4 v16
      ok (core.result.Result.Ok (), { self with run := r2, x := z })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil::batch::{frazil::batch::Batch}::nonces_after]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.nonces_after
  (self : batch.Batch) (before : core.result.Result Unit seed_engine.Abort)
  (s : Std.Usize) (m : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← seed_engine.run.Run.impl.done self.run
    let p ← seed_engine.run.Run.impl.plan self.run
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
        self.layout.nonces s
    let i1 ← seed_engine.program.Plan.ready p n.x
    if i = i1
    then batch.Batch.form_nonces self s m
    else ok (core.result.Result.Ok (), self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self)

/-- [frazil::batch::{frazil::batch::Batch}::nonces]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.nonces_loop.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × batch.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some s =>
    let (result1, self1) ← batch.Batch.nonces_after self result s m
    ok (cont (iter1, self1, result1))

/-- [frazil::batch::{frazil::batch::Batch}::nonces]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.nonces_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (m : Std.Usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  loop
    (fun (iter1, self1, result1) => batch.Batch.nonces_loop.body m iter1 self1
      result1)
    (iter, self, result)

/-- [frazil::batch::{frazil::batch::Batch}::nonces]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.nonces
  (self : batch.Batch) (m : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let i := alloc.vec.Vec.len self.layout.nonces
  batch.Batch.nonces_loop { start := 0#usize, «end» := i } self m
    (core.result.Result.Ok ())

/-- [frazil::batch::{frazil::batch::Batch}::odd]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.odd_loop0.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec batch.Nonces)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
        v s
    let v1 ← Array.index_usize n.lifts 0#usize
    let s1 := alloc.vec.Vec.deref v1
    let b ← batch.odd r s1
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
        v s
    let v2 ← Array.index_usize n1.lifts 1#usize
    let s2 := alloc.vec.Vec.deref v2
    let b1 ← batch.odd r s2
    ok (cont (iter1, (out || b) || b1))

/-- [frazil::batch::{frazil::batch::Batch}::odd]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.odd_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec batch.Nonces) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => batch.Batch.odd_loop0.body r v iter1 out1)
    (iter, out)

/-- [frazil::batch::{frazil::batch::Batch}::odd]: loop body 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.odd_loop1.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec batch.Kits)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits) v
        s
    let s1 := alloc.vec.Vec.deref k.circle
    let b ← batch.odd r s1
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits) v
        s
    let s2 := alloc.vec.Vec.deref k1.low
    let b1 ← batch.odd r s2
    ok (cont (iter1, (out || b) || b1))

/-- [frazil::batch::{frazil::batch::Batch}::odd]: loop 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.odd_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec batch.Kits) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => batch.Batch.odd_loop1.body r v iter1 out1)
    (iter, out)

/-- [frazil::batch::{frazil::batch::Batch}::odd]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.odd (self : batch.Batch) : Result Bool := do
  let i := alloc.vec.Vec.len self.layout.nonces
  let out ←
    batch.Batch.odd_loop0 { start := 0#usize, «end» := i } self.run
      self.layout.nonces false
  let i1 := alloc.vec.Vec.len self.layout.kits
  batch.Batch.odd_loop1 { start := 0#usize, «end» := i1 } self.run
    self.layout.kits out

/-- [frazil::batch::{frazil::batch::Batch}::give_masks]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.give_masks_loop.body
  (v : alloc.vec.Vec batch.Kits)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
  2#usize))) (p : profile.Profile) (s : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some j =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
        (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)))) z
    let s1 := alloc.vec.Vec.deref v1
    let planes ← fixed.planes p s1 (s, count) j
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits) v
        s
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) k.verdicts j
    let r1 ← seed_engine.run.Run.give_bits r w planes
    ok (cont (iter1, r1))

/-- [frazil::batch::{frazil::batch::Batch}::give_masks]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.give_masks_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec batch.Kits)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
  2#usize))) (p : profile.Profile) (s : Std.Usize) (count : Std.Usize) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1) => batch.Batch.give_masks_loop.body v z p s count iter1
      r1)
    (iter, r)

/-- [frazil::batch::{frazil::batch::Batch}::give_masks]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.give_masks
  (self : batch.Batch) (p : profile.Profile) (s : Std.Usize) :
  Result batch.Batch
  := do
  let p1 ← seed_engine.run.Run.impl.plan self.run
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits)
      self.layout.kits s
  let count ← seed_engine.program.Plan.count p1 k.covered
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits)
      self.layout.kits s
  let i := alloc.vec.Vec.len k1.opened
  let r ←
    batch.Batch.give_masks_loop { start := 0#usize, «end» := i } self.run
      self.layout.kits self.verdicts p s count
  ok { self with run := r }

/-- [frazil::batch::{frazil::batch::Batch}::masks]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.masks_loop.body
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch)
    batch.Batch)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let self1 ← batch.Batch.give_masks self p s
    ok (cont (iter1, self1))

/-- [frazil::batch::{frazil::batch::Batch}::masks]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.masks_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (p : profile.Profile) :
  Result batch.Batch
  := do
  loop
    (fun (iter1, self1) => batch.Batch.masks_loop.body p iter1 self1)
    (iter, self)

/-- [frazil::batch::{frazil::batch::Batch}::masks]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.masks
  (self : batch.Batch) (p : profile.Profile) (keys : seed_engine.keys.Keys) :
  Result batch.Batch
  := do
  let a ← seed_engine.run.Run.impl.rid self.run
  let i ← items.Order.made_kits self.order p
  let z ← fixed.verdict_masks p keys a i
  let i1 := alloc.vec.Vec.len self.layout.kits
  batch.Batch.masks_loop { start := 0#usize, «end» := i1 }
    { self with verdicts := z } p

/-- [frazil::batch::{frazil::batch::Batch}::begin]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.begin_loop0.body
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (d : draw.Drawn) (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    (seed_engine.run.Run × draw.Drawn × key.Share))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, d, share))
  | some y =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v y
    let s := alloc.vec.Vec.deref share.gamma
    let oa ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        draw.OfAttempt) d.attempts y
    let s1 := alloc.vec.Vec.deref oa.gamma
    let v1 ← batch.gap s s1
    let r1 ← seed_engine.run.Run.give_large r w v1
    ok (cont (iter1, r1))

/-- [frazil::batch::{frazil::batch::Batch}::begin]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.begin_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (d : draw.Drawn) (share : key.Share) :
  Result (seed_engine.run.Run × draw.Drawn × key.Share)
  := do
  loop
    (fun (iter1, r1) => batch.Batch.begin_loop0.body v d share iter1 r1)
    (iter, r)

/-- [frazil::batch::{frazil::batch::Batch}::begin]: loop body 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.begin_loop1.body
  (v : alloc.vec.Vec batch.Nonces) (d : draw.Drawn) (share : key.Share)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    (seed_engine.run.Run × draw.Drawn))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, d))
  | some s =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
        v s
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) d.r s
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← batch.minus s1
    let r1 ← seed_engine.run.Run.give_wide r n.minus v2
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
        v s
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) share.ring s
    let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v3
    let r2 ← seed_engine.run.Run.give_wide r1 n1.key v4
    ok (cont (iter1, r2))

/-- [frazil::batch::{frazil::batch::Batch}::begin]: loop 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.begin_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec batch.Nonces) (d : draw.Drawn) (share : key.Share) :
  Result (seed_engine.run.Run × draw.Drawn)
  := do
  loop
    (fun (iter1, r1) => batch.Batch.begin_loop1.body v d share iter1 r1)
    (iter, r)

/-- [frazil::batch::{frazil::batch::Batch}::begin]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.begin
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let i := alloc.vec.Vec.len self.layout.gammas
  let (r, d, share1) ←
    batch.Batch.begin_loop0 { start := 0#usize, «end» := i } self.run
      self.layout.gammas self.drawn share
  let i1 := alloc.vec.Vec.len self.layout.nonces
  let (r1, d1) ←
    batch.Batch.begin_loop1 { start := 0#usize, «end» := i1 } r
      self.layout.nonces d share1
  ok { self with run := r1, drawn := d1 }

/-- [frazil::batch::{frazil::batch::Batch}::work]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.work
  (self : batch.Batch) (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let done1 ← seed_engine.run.Run.impl.done self.run
  let self1 ←
    if done1 = 0#usize
    then
      do
      let a ← seed_engine.run.Run.impl.rid self.run
      let d ← draw.batch keys share.group.profile self.order a self.without
      batch.Batch.begin { self with drawn := d } share
    else ok self
  let self2 ←
    if done1 = 0#usize
    then
      do
      let b ← profile.Profile.fixed share.group.profile
      if b
      then batch.Batch.masks self1 share.group.profile keys
      else ok self1
    else ok self1
  let bad ← if done1 = 1#usize
            then batch.Batch.odd self2
            else ok false
  let b ← levers.Profile.pulls share.group.profile levers.DRAWS
  let (self3, r) ←
    if b
    then
      do
      let (r1, self4) ←
        batch.levers.Batch.levered self2 share.group.profile share.me
      ok (self4, r1)
    else
      do
      let s ← profile.Profile.small share.group.profile
      let (r1, self4) ← batch.Batch.nonces self2 s.m
      ok (self4, r1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self4) ← batch.Batch.kits self3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      if bad
      then ok (core.result.Result.Err seed_engine.Abort.Test, self4)
      else ok (core.result.Result.Ok (), self4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self3)

/-- [frazil::batch::{frazil::batch::Batch}::checked]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.checked
  (self : batch.Batch) (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let (result, self1) ← batch.Batch.work self share keys
  let b ← core.result.Result.is_err result
  if b
  then
    let r ← seed_engine.run.Run.stop self1.run
    ok (result, { self1 with run := r })
  else ok (result, self1)

/-- [frazil::batch::{frazil::batch::Batch}::step]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.step
  (self : batch.Batch) (share : key.Share)
  (p : (seed_engine.keys.Keys × seed_engine.keys.Keys)) (reply : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    batch.Batch)
  := do
  let (keys, second) := p
  let (r, r1) ← seed_engine.run.Run.take self.run keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, self1) ← batch.Batch.checked { self with run := r1 } share second
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r3, r4) ← seed_engine.run.Run.send self1.run keys
      ok (r3, { self1 with run := r4 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r3, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r2, { self with run := r1 })

/-- [frazil::batch::{frazil::batch::Batch}::waits_for_verdict]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.waits_for_verdict (self : batch.Batch) : Result Bool := do
  seed_engine.run.Run.waits_for_verdict self.run

/-- [frazil::batch::{frazil::batch::Batch}::scale]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.scale
  (self : batch.Batch) (p : profile.Profile) (y : Std.Usize) :
  Result batch.Batch
  := do
  let i ← profile.Profile.modulus p
  let modulus ← draw.Modulus.new i
  let slot ← y % p.slots
  let «at» ← y / p.slots
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Nonces)
      self.layout.nonces slot
  let s ← seed_engine.run.Run.public_wide self.run n.shown
  let i1 ← 256#usize * «at»
  let shown ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s
      { start := i1 }
  let (oa, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      draw.OfAttempt) self.drawn.attempts y
  let (s1, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) oa.u { «end» := 256#usize }
  let i2 ← profile.Profile.ring p 0#usize
  let i3 ← 1#u64 <<< i2
  let s2 ← batch.add_scaled modulus s1 shown i3
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
  if b
  then
    let (_, p1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public))
        self.layout.gammas y
    let shown1 ← seed_engine.run.Run.public_wide self.run p1
    let v := index_mut_back1 s2
    let v1 := index_mut_back { oa with u := v }
    let (oa1, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        draw.OfAttempt) v1 y
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut oa1.scaled)
    let i4 ← seed_engine.large.P
    let s4 ← batch.add_scaled modulus s3 shown1 i4
    let v2 := deref_mut_back s4
    let v3 := index_mut_back2 { oa1 with scaled := v2 }
    ok { self with drawn := { self.drawn with attempts := v3 } }
  else
    let v := index_mut_back1 s2
    let v1 := index_mut_back { oa with u := v }
    ok { self with drawn := { self.drawn with attempts := v1 } }

/-- [frazil::batch::{frazil::batch::Batch}::attempt]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.attempt
  (self : batch.Batch) (p : profile.Profile) (y : Std.Usize) (out : items.Made)
  :
  Result (batch.Batch × items.Made)
  := do
  let s ← profile.Profile.small p
  let slot ← y % p.slots
  let «at» ← y / p.slots
  let count ← items.in_slot self.order.attempts p.slots slot
  let self1 ← batch.Batch.scale self p y
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)))) self1.x
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec Std.U64) 2#usize)) v slot
  let v1 ← Array.index_usize a 0#usize
  let s1 := alloc.vec.Vec.deref v1
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← profile.Profile.ring p 0#usize
  let first ← batch.part s1 («at», count, i) s.m i1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)))) self1.x
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec Std.U64) 2#usize)) v2 slot
  let v3 ← Array.index_usize a1 1#usize
  let s2 := alloc.vec.Vec.deref v3
  let i2 ← Array.index_usize profile.PLACES 1#usize
  let i3 ← profile.Profile.ring p 1#usize
  let second ← batch.part s2 («at», count, i2) s.m i3
  let («from», index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      draw.OfAttempt) self1.drawn.attempts y
  let (mask, v4) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) «from».mask
  let (own, v5) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) «from».own
  let v6 ←
    alloc.vec.Vec.push out.nonces
      ({
         slot,
         x := (Array.make 2#usize [ first, second ]),
         mask,
         own,
         seed := none
       } : items.Nonce)
  let (packed, v7) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      «from».packed
  let (u, v8) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) «from».u
  let (gamma, v9) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64)
      «from».scaled
  let (labels, v10) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      «from».labels
  let v11 ←
    alloc.vec.Vec.push out.attempts ({ packed, u, gamma, labels } :
      items.Attempt)
  let v12 :=
    index_mut_back
      {
        «from»
          with
          mask := v4,
          packed := v7,
          u := v8,
          scaled := v9,
          labels := v10,
          own := v5
      }
  ok ({ self1 with drawn := { self1.drawn with attempts := v12 } },
    { out with nonces := v6, attempts := v11 })

/-- [frazil::batch::{frazil::batch::Batch}::kit]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.kit_loop.body
  (r : seed_engine.run.Run)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
  2#usize))) (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 2#usize)
  (i4 : Std.Usize) (r1 : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (y : Std.Usize) («at» : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (v1 : alloc.vec.Vec seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some j =>
    let b2 ←
      profile.Profile.fixed
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r1,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        }
    let i10 ←
      if b2
      then
        do
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.program.Public) v1 j
        let s1 ← seed_engine.run.Run.public_bits r p
        let i11 ← «at» / 64#usize
        let i12 ← Slice.index_usize s1 i11
        let i13 ← «at» % 64#usize
        let i14 ← i12 >>> i13
        let i15 ← lift (UScalar.cast .U8 i14)
        let shown ← lift (i15 &&& 1#u8)
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            2#usize (Array.Insts.ZeroizeZeroize 8#usize
            (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)))) z
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            (Array Std.U128 8#usize) 2#usize)) v3 y
        let a2 ← Array.index_usize a1 1#usize
        let i16 ← fixed.point a2 j
        ok (shown ^^^ i16)
      else
        do
        let w ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.program.Wire) v j
        let s1 ← seed_engine.run.Run.bits r w
        let s2 ←
          profile.Profile.small
            {
              form := f,
              t := i,
              n := i1,
              f := i2,
              slots := i3,
              panels := a,
              digits := i4,
              row := r1,
              last := i5,
              level := i6,
              late := b,
              seeds := s,
              cheaters := i7,
              signers := i8,
              firm := b1,
              guards := g,
              levers := i9
            }
        batch.point s1 s2.m «at»
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
        j
    let v3 := index_mut_back i10
    ok (cont (iter1, v3))

/-- [frazil::batch::{frazil::batch::Batch}::kit]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.kit_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
  2#usize))) (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 2#usize)
  (i4 : Std.Usize) (r1 : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (y : Std.Usize) («at» : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (v1 : alloc.vec.Vec seed_engine.program.Public) (v2 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v3) => batch.Batch.kit_loop.body r z f i i1 i2 i3 a i4 r1 i5
      i6 b s i7 i8 b1 g i9 y «at» v v1 iter1 v3)
    (iter, v2)

/-- [frazil::batch::{frazil::batch::Batch}::kit]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.kit
  (self : batch.Batch) (p : profile.Profile) (y : Std.Usize) :
  Result items.Kit
  := do
  let i ← profile.Profile.modulus p
  let modulus ← draw.Modulus.new i
  let slot ← y % p.slots
  let «at» ← y / p.slots
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Kits)
      self.layout.kits slot
  let s ← seed_engine.run.Run.public_wide self.run l.shown
  let i1 ← Slice.index_usize s «at»
  let i2 ← 1#u64 <<< profile.CIRCLE
  let shown ← draw.Modulus.scaled modulus i1 i2
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.drawn.masks y
  let i4 ← draw.Modulus.add modulus i3 shown
  let i5 ← profile.Profile.cells p
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i5
  let i6 ← profile.Profile.cells p
  let v1 ←
    batch.Batch.kit_loop { start := 0#usize, «end» := i6 } self.run
      self.verdicts p.form p.t p.n p.f p.slots p.panels p.digits p.row 
      p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards
      p.levers y «at» l.verdicts l.opened v
  ok { slot, mask := i4, bits := v1 }

/-- [frazil::batch::{frazil::batch::Batch}::made]: loop body 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.made_loop0.body
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Batch) (out : items.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    items.Made) (batch.Batch × items.Made))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some y =>
    let (self1, out1) ← batch.Batch.attempt self p y out
    ok (cont (iter1, self1, out1))

/-- [frazil::batch::{frazil::batch::Batch}::made]: loop 0:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.made_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (p : profile.Profile) (out : items.Made) :
  Result (batch.Batch × items.Made)
  := do
  loop
    (fun (iter1, self1, out1) => batch.Batch.made_loop0.body p iter1 self1
      out1)
    (iter, self, out)

/-- [frazil::batch::{frazil::batch::Batch}::made]: loop body 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil.batch.Batch.made_loop1.body
  (self : batch.Batch) (p : profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (out : items.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Made)
    items.Made)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let k ← batch.Batch.kit self p y
    let v ← alloc.vec.Vec.push out.kits k
    ok (cont (iter1, { out with kits := v }))

/-- [frazil::batch::{frazil::batch::Batch}::made]: loop 1:
    Source: 'frazil/src/batch.rs' -/
@[rust_loop]
def _root_.frazil.batch.Batch.made_loop1
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (p : profile.Profile) (out : items.Made) :
  Result items.Made
  := do
  loop
    (fun (iter1, out1) => batch.Batch.made_loop1.body self p iter1 out1)
    (iter, out)

/-- [frazil::batch::{frazil::batch::Batch}::made]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.made
  (self : batch.Batch) (p : profile.Profile) (digest : Array Std.U8 64#usize) :
  Result (items.Made × batch.Batch)
  := do
  let rid ← seed_engine.run.Run.impl.rid self.run
  let kits ← items.Order.made_kits self.order p
  let (steps, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      self.drawn.steps
  let (own_step, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      self.drawn.own_step
  let nonces := alloc.vec.Vec.with_capacity items.Nonce self.order.attempts
  let attempts := alloc.vec.Vec.with_capacity items.Attempt self.order.attempts
  let v2 := alloc.vec.Vec.with_capacity items.Kit kits
  let (self1, out) ←
    batch.Batch.made_loop0 { start := 0#usize, «end» := self.order.attempts }
      { self with drawn := { self.drawn with steps := v, own_step := v1 } } p
      {
        order := self.order,
        rid,
        digest,
        nonces,
        attempts,
        kits := v2,
        steps,
        own_step
      }
  let out1 ←
    batch.Batch.made_loop1 { start := 0#usize, «end» := kits } self1 p out
  ok (out1, self1)

/-- [frazil::batch::{frazil::batch::Batch}::finish]:
    Source: 'frazil/src/batch.rs' -/
def _root_.frazil.batch.Batch.finish
  (self : batch.Batch) (share : key.Share) (reply : Slice Std.U8) :
  Result (core.result.Result items.Made seed_engine.Abort)
  := do
  let (r, r1) ← seed_engine.run.Run.finish self.run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (m, _) ←
      batch.Batch.made { self with run := r1 } share.group.profile val
    ok (core.result.Result.Ok m)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      items.Made (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil::batch::{frazil::batch::Builder}::lifted]:
    Source: 'frazil/src/lib.rs' -/
def _root_.frazil.batch.Builder.lifted
  (self : batch.Builder) (p : profile.Profile) (short : Bool)
  (count : Std.Usize) :
  Result ((Array (alloc.vec.Vec batch.Lift) 2#usize) × batch.Builder)
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← i * count
  let ((first, _), self1) ← batch.Builder.part self p short 0#usize i1 0#usize
  let i2 ← Array.index_usize profile.PLACES 1#usize
  let i3 ← i2 * count
  let ((v, _), self2) ← batch.Builder.part self1 p short 1#usize i3 0#usize
  ok (Array.make 2#usize [ first, v ], self2)

/-- [frazil::batch::{frazil::batch::Batch}::start]:
    Source: 'frazil/src/lib.rs' -/
def _root_.frazil.batch.Batch.start
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt)
  (p : (seed_engine.name.Request × (Slice Std.U8))) (order : items.Order)
  (without : (Std.U64 × Std.U64)) :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (request, held) := p
  let s := alloc.vec.Vec.deref request.body
  let r ← sealed.asked share.group.profile s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p1 =>
    let (asked, body) := p1
    let (i, _) := without
    let r1 ← batch.Layout.new asked keys.terms order i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (layout, plan) := val
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 request.kid
          share.group.kid
      if b
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        if keys.me != share.me
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let v ← items.Order.encode order
          let b1 ←
            Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global
              core.cmp.PartialEqU8 body v
          if b1
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let r2 ← seed_engine.run.Run.start keys salt request held plan
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (run, out) := val1
              let drawn ← draw.Drawn.Insts.CoreDefaultDefault.default
              let x ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 2#usize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U64.Insts.ZeroizeDefaultIsZeroes)))) (alloc.vec.Vec.new
                  (Array (alloc.vec.Vec Std.U64) 2#usize))
              let verdicts ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 2#usize
                  (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
                  U128.Insts.ZeroizeDefaultIsZeroes)))) (alloc.vec.Vec.new
                  (Array (Array Std.U128 8#usize) 2#usize))
              ok (core.result.Result.Ok
                ({ run, layout, order, drawn, x, verdicts, without := i },
                out))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

end frazil
