-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineProgram.Types
import Rust.SeedEngineProgram.Models
import Rust.SeedEngineProgram.Funs.ProgramHooks
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SaturatingPow
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::{seed_engine::program::Program}::slot_of]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.slot_of
  (self : program.Program) (ring : program.Ring) : Result Std.Usize := do
  let first : Bool ←
    match ring with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok true
    | program.Ring.K => ok false
    | program.Ring.F => ok true
    | program.Ring.Z _ => ok false
    | program.Ring.L _ => ok false
    | program.Ring.P => ok true
    | program.Ring.Six => ok true
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok true
    | program.Ring.Large6 => ok true
  if self.follows
  then ok self.slot
  else if first
       then ok 0#usize
       else ok self.slot

/-- [seed_engine::program::{seed_engine::program::Program}::need]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.need
  (self : program.Program) (holds : Bool) : Result program.Program := do
  ok { self with refused := (self.refused || (¬ holds)) }

/-- [seed_engine::program::served]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.served (ring : program.Ring) : Result Bool := do
  let b : Bool ←
    match ring with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok false
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z i =>
      match i.val with
      | 0 => ok true
      | _ => if 42#usize <= i
             then ok true
             else ok false
    | program.Ring.L _ => ok false
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok false
    | program.Ring.Large6 => ok false
  ok (¬ b)

/-- [seed_engine::program::{seed_engine::program::Program}::node]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.node
  (self : program.Program) (ring : program.Ring) (count : Std.Usize)
  (ready : Std.Usize) (known : Std.U32) (op : program.Op) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.served ring
  let self1 ← program.Program.need self ((count > 0#usize) && b)
  let slot ← program.Program.slot_of self1 ring
  let v ←
    alloc.vec.Vec.push self1.plan.nodes
      ({ ring, count, ready, known, output := false, slot, sealed := false, op
       } : program.Node)
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  ok (i1, { self1 with plan := { self1.plan with nodes := v } })

/-- [seed_engine::program::{seed_engine::program::Program}::shown]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.shown
  (self : program.Program) (ring : program.Ring) (count : Std.Usize)
  (ready : Std.Usize) (given : Bool) :
  Result (program.Public × program.Program)
  := do
  let v ←
    alloc.vec.Vec.push self.plan.publics ({ ring, count, ready, given } :
      program.Shown)
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  ok (i1, { self with plan := { self.plan with publics := v } })

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Dot}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Dot.Insts.CoreCloneClone.clone
  (self : program.Dot) : Result program.Dot := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Dot}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Dot.Insts.CoreCloneClone : core.clone.Clone program.Dot := {
  clone := program.Dot.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Line}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Line.Insts.CoreCloneClone.clone
  (self : program.Line) : Result program.Line := do
  let r ← program.Ring.Insts.CoreCloneClone.clone self.ring
  let i ← lift (core.clone.impls.CloneUsize.clone self.count)
  let f ← program.Form.Insts.CoreCloneClone.clone self.form
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Wire.Insts.CoreCloneClone self.wire
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Public.Insts.CoreCloneClone self.public
  let o2 ←
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneUsize
      self.slot
  let i1 ← lift (core.clone.impls.CloneU64.clone self.rule)
  let o3 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Dot.Insts.CoreCloneClone self.dot
  let v ← alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone self.parts
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.name)
  ok
    {
      ring := r,
      count := i,
      form := f,
      wire := o,
      «public» := o1,
      slot := o2,
      rule := i1,
      dot := o3,
      parts := v,
      «name» := i2
    }

/-- [seed_engine::program::covering::{seed_engine::program::Program}::on_covering]:
    Source: 'seed-engine/src/program/covering.rs' -/
def _root_.seed_engine.program.covering.Program.on_covering
  (self : program.Program) : Result program.Program := do
  let self1 ← program.Program.need self (¬ self.plan.run)
  let b ← program.firm.Plan.is_firm self1.plan
  let self2 ← program.Program.need self1 (¬ b)
  ok { self2 with plan := { self2.plan with covered := true } }

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Family> for seed_engine::program::Family}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Family.Insts.CoreCmpPartialEqFamily : core.cmp.PartialEq
  program.Family program.Family := {
  eq := program.Family.Insts.CoreCmpPartialEqFamily.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Family.Insts.CoreCmpPartialEqFamily
}

/-- [seed_engine::program::runs::taken]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.taken (node : program.Node) : Result Bool := do
  match node.op with
  | program.Op.Drawn _ _ => ok true
  | program.Op.Second _ _ => ok true
  | program.Op.Low _ => ok true
  | program.Op.Sum _ _ => ok true
  | program.Op.Given => ok (node.known = 0#u32)
  | program.Op.OfSet _ => ok false
  | program.Op.Shown => ok true
  | program.Op.Xor _ _ => ok true
  | program.Op.Not _ => ok true
  | program.Op.And _ _ => ok true
  | program.Op.Flip _ _ => ok true
  | program.Op.Concat _ => ok true
  | program.Op.Pick _ _ => ok true
  | program.Op.Zero => ok true

/-- [seed_engine::program::covering::{seed_engine::program::Program}::fit_covering]: loop body 0:
    Source: 'seed-engine/src/program/covering.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.covering.Program.fit_covering_loop0.body
  (v : alloc.vec.Vec program.Region) (iter : core.ops.range.Range Std.Usize)
  (known : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done known)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        program.Family.Insts.CoreCmpPartialEqFamily r.family program.Family.All
    ok (cont (iter1, known || b))

/-- [seed_engine::program::covering::{seed_engine::program::Program}::fit_covering]: loop 0:
    Source: 'seed-engine/src/program/covering.rs' -/
@[rust_loop]
def _root_.seed_engine.program.covering.Program.fit_covering_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (known : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, known1) => program.covering.Program.fit_covering_loop0.body v
      iter1 known1)
    (iter, known)

/-- [seed_engine::program::covering::{seed_engine::program::Program}::fit_covering]: loop body 1:
    Source: 'seed-engine/src/program/covering.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.covering.Program.fit_covering_loop1.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (known : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done known)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b ← program.runs.taken n
    ok (cont (iter1, known || (¬ b)))

/-- [seed_engine::program::covering::{seed_engine::program::Program}::fit_covering]: loop 1:
    Source: 'seed-engine/src/program/covering.rs' -/
@[rust_loop]
def _root_.seed_engine.program.covering.Program.fit_covering_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (known : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, known1) => program.covering.Program.fit_covering_loop1.body v
      iter1 known1)
    (iter, known)

/-- [seed_engine::program::covering::{seed_engine::program::Program}::fit_covering]:
    Source: 'seed-engine/src/program/covering.rs' -/
def _root_.seed_engine.program.covering.Program.fit_covering
  (self : program.Program) : Result program.Program := do
  let i := alloc.vec.Vec.len self.plan.regions
  let known ←
    program.covering.Program.fit_covering_loop0
      { start := 0#usize, «end» := i } self.plan.regions false
  let i1 := alloc.vec.Vec.len self.plan.nodes
  let known1 ←
    program.covering.Program.fit_covering_loop1
      { start := 0#usize, «end» := i1 } self.plan.nodes known
  program.Program.need self (¬ (self.plan.covered && known1))

/-- [seed_engine::program::runs::{impl core::default::Default for seed_engine::program::runs::Growth}::default]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Growth.Insts.CoreDefaultDefault.default
  : Result program.runs.Growth := do
  let b ← core.default.DefaultBool.default
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Bool
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default program.runs.Ahead
  let t ←
    TupleVUT.Insts.CoreDefaultDefault.default core.default.DefaultUsize
      core.default.DefaultUsize core.default.DefaultUsize
  ok
    {
      fixed := b,
      covered := v,
      steps := (core.default.DefaultUsize.default),
      nodes := (core.default.DefaultUsize.default),
      regions := (core.default.DefaultUsize.default),
      ahead := v1,
      tagged := t,
      tallies := (core.default.DefaultUsize.default),
      without := (core.default.DefaultU64.default)
    }

/-- [seed_engine::program::{seed_engine::program::Program}::new]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.new
  (terms1 : keys.Terms) (parties : program.Parties) :
  Result program.Program
  := do
  let f ← lift (UScalar.cast .U32 terms1.f)
  let b ← keys.Terms.valid terms1
  let (parties1, good) ←
    if b
    then
      do
      let i ← lift (parties.preparers ||| parties.outsiders)
      let i1 ← i >>> terms1.n
      let (b1, b2) ←
        if i1 = 0#u32
        then
          do
          let i2 ← lift (parties.preparers &&& parties.outsiders)
          if i2 = 0#u32
          then
            let i3 ← lift (parties.wide ||| parties.narrow)
            let i4 ← lift (~~~ parties.preparers)
            let i5 ← lift (i3 &&& i4)
            if i5 = 0#u32
            then
              let i6 ← core.num.U32.count_ones parties.wide
              let i7 ← 2#u32 * f
              if i6 > i7
              then
                let i8 ← core.num.U32.count_ones parties.narrow
                if i8 > f
                then
                  if parties.folds
                  then
                    let b3 : Bool ←
                      if terms1.slots = 1#usize
                      then ok true
                      else
                        do
                        let i9 ← core.num.U32.count_ones parties.preparers
                        let i10 ← lift (UScalar.cast .Usize i9)
                        ok (i10 = terms1.n)
                    ok (true, b3)
                  else
                    let i9 ← core.num.U32.count_ones parties.preparers
                    let i10 ← 3#u32 * f
                    let b3 : Bool ←
                      if i9 > i10
                      then
                        if terms1.slots = 1#usize
                        then ok true
                        else
                          do
                          let i11 ← core.num.U32.count_ones parties.preparers
                          let i12 ← lift (UScalar.cast .Usize i11)
                          ok (i12 = terms1.n)
                      else ok false
                    ok (false, b3)
                else ok (parties.folds, false)
              else ok (parties.folds, false)
            else ok (parties.folds, false)
          else ok (parties.folds, false)
        else ok (parties.folds, false)
      ok ({ parties with folds := b1 }, b2)
    else ok (parties, false)
  let growth ← program.runs.Growth.Insts.CoreDefaultDefault.default
  ok
    {
      plan :=
        {
          terms := terms1,
          parties := parties1,
          nodes := (alloc.vec.Vec.new program.Node),
          steps := (alloc.vec.Vec.new program.Step),
          publics := (alloc.vec.Vec.new program.Shown),
          lines := (alloc.vec.Vec.new program.Line),
          regions := (alloc.vec.Vec.new program.Region),
          ties := (alloc.vec.Vec.new (alloc.vec.Vec program.Wire)),
          numbers := (alloc.vec.Vec.new program.Numbers),
          factors := (alloc.vec.Vec.new Std.Usize),
          factors_ready := 0#usize,
          own_wires := 0#usize,
          link := none,
          weighed := 0#usize,
          folds := (alloc.vec.Vec.new program.Folds),
          run := false,
          checks := (alloc.vec.Vec.new program.runs.Checked),
          covered := false,
          rounds := (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)),
          firm := none,
          seals := none
        },
      slot := 0#usize,
      follows := false,
      packs := true,
      «name» := (0#usize, 0#usize),
      growth,
      wide := none,
      hides := false,
      refused := (¬ good)
    }

/-- [seed_engine::program::{seed_engine::program::Program}::step]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.step
  (self : program.Program) (round : Std.Usize) (kind : program.Kind)
  (ring : program.Ring) (count : Std.Usize) (senders : Std.U32) :
  Result (Std.Usize × program.Program)
  := do
  let i ← lift (~~~ self.plan.parties.preparers)
  let i1 ← lift (senders &&& i)
  let self1 ←
    program.Program.need self ((((round > 0#usize) && (count > 0#usize)) &&
      (senders != 0#u32)) && (i1 = 0#u32))
  let self2 ← program.sealed.Program.enrol self1
  let v ←
    alloc.vec.Vec.push self2.plan.steps
      ({
         round,
         kind,
         ring,
         count,
         senders,
         form := none,
         mask := none,
         out := none,
         «public» := none,
         voids := none,
         packed := none,
         read := false,
         slot := 0#usize,
         dot := none,
         inner := none,
         parts := (alloc.vec.Vec.new program.Wire),
         also := (alloc.vec.Vec.new (program.Wire × program.Wire)),
         unseen := 0#u32,
         part := 0#usize
       } : program.Step)
  let i2 := alloc.vec.Vec.len v
  let i3 ← i2 - 1#usize
  ok (i3, { self2 with plan := { self2.plan with steps := v } })

/-- [seed_engine::program::{seed_engine::program::Program}::noted]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.noted
  (self : program.Program) (sender : Std.Usize) (ring : program.Ring)
  (count : Std.Usize) (round : Std.Usize) :
  Result ((program.Place × program.Public) × program.Program)
  := do
  let self1 ← program.Program.need self (sender < 32#usize)
  let i ← sender % 32#usize
  let i1 ← 1#u32 <<< i
  let («at», self2) ←
    program.Program.step self1 round (program.Kind.Note sender) ring count i1
  let («public», self3) ← program.Program.shown self2 ring count round false
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self3.plan.steps «at»
  let v := index_mut_back { s with «public» := (some «public») }
  ok ((«at», «public»), { self3 with plan := { self3.plan with steps := v } })

/-- [seed_engine::program::runs::RINGS]
    Source: 'seed-engine/src/program/runs.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.program.runs.RINGS
  : Array (program.Ring × program.Ring × Std.Usize) 3#usize :=
  Array.make 3#usize [
    (program.Ring.Bit, program.Ring.K, 256#usize), (program.Ring.Residue,
    program.Ring.F, 11#usize), (program.Ring.Short, program.Ring.P26, 26#usize)
    ]

/-- [seed_engine::program::{seed_engine::program::Program}::holders]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.holders (self : program.Program) : Result Std.U32 := do
  let b ← keys.Terms.valid self.plan.terms
  if b
  then let i ← 1#u32 <<< self.plan.terms.n
       i - 1#u32
  else ok 0#u32

/-- [seed_engine::program::{seed_engine::program::Program}::knows]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.knows
  (self : program.Program) (family1 : program.Family) :
  Result (Std.U32 × program.Program)
  := do
  let all ← program.Program.holders self
  match family1 with
  | program.Family.All => ok (0#u32, self)
  | program.Family.Known owner within =>
    let i ← lift (~~~ all)
    let i1 ← lift (within &&& i)
    let i2 ← core.num.U32.count_ones within
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← owner % 32#usize
    let i5 ← self.plan.parties.preparers >>> i4
    let i6 ← lift (i5 &&& 1#u32)
    let self1 ←
      program.Program.need self (((owner < 32#usize) && (i6 = 1#u32)) && ((i1 =
        0#u32) && (i3 <= self.plan.terms.f)))
    let i7 ← owner % 32#usize
    let i8 ← within >>> i7
    let i9 ← lift (i8 &&& 1#u32)
    let self2 ← program.Program.need self1 (i9 = 0#u32)
    let i10 ← owner % 32#usize
    let i11 ← 1#u32 <<< i10
    ok (i11, self2)
  | program.Family.One u =>
    let i ← lift (~~~ all)
    let i1 ← lift (u &&& i)
    let i2 ← core.num.U32.count_ones u
    let i3 ← lift (UScalar.cast .Usize i2)
    let self1 ←
      program.Program.need self ((i1 = 0#u32) && (i3 = self.plan.terms.f))
    let i4 ← lift (~~~ u)
    let i5 ← lift (all &&& i4)
    ok (i5, self1)

/-- [seed_engine::program::binary]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.binary (ring : program.Ring) : Result Bool := do
  match ring with
  | program.Ring.Bit => ok false
  | program.Ring.Residue => ok false
  | program.Ring.K => ok false
  | program.Ring.F => ok false
  | program.Ring.Z _ => ok true
  | program.Ring.L _ => ok false
  | program.Ring.P => ok false
  | program.Ring.Six => ok false
  | program.Ring.Short => ok false
  | program.Ring.P26 => ok false
  | program.Ring.Large => ok false
  | program.Ring.Large6 => ok false

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.drawn_as_loop0.body
  (v : alloc.vec.Vec program.Region) (p : (Std.Usize × Std.Usize))
  (stream : program.Use) (family1 : program.Family) (unit : program.Unit)
  (slot : Std.Usize) (also : Std.U32) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v i
    let b ← program.Use.Insts.CoreCmpPartialEqUse.eq r.stream stream
    if b
    then
      let b1 ← program.Family.Insts.CoreCmpPartialEqFamily.eq r.family family1
      if b1
      then
        let b2 ← program.Unit.Insts.CoreCmpPartialEqUnit.eq r.unit unit
        if b2
        then
          if r.also = also
          then
            let b3 := core.option.Option.is_none r.copy
            if b3
            then
              let b4 ←
                Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
                  core.cmp.PartialEqUsize r.name p
              if b4
              then
                if r.slot = slot
                then
                  if r.apart
                  then ok (cont (iter1, «at»))
                  else ok (cont (iter1, i))
                else ok (cont (iter1, «at»))
              else ok (cont (iter1, «at»))
            else ok (cont (iter1, «at»))
          else ok (cont (iter1, «at»))
        else ok (cont (iter1, «at»))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.drawn_as_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (p : (Std.Usize × Std.Usize)) (stream : program.Use)
  (family1 : program.Family) (unit : program.Unit) (slot : Std.Usize)
  (also : Std.U32) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => program.Program.drawn_as_loop0.body v p stream family1
      unit slot also iter1 at1)
    (iter, «at»)

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.drawn_as_loop1.body
  (name1 : (Std.Usize × Std.Usize)) (stream : program.Use)
  (family1 : program.Family) (unit : program.Unit) (also : Std.U32)
  («at» : Std.Usize) (further : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Region)) (alloc.vec.Vec program.Region))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        further i
    let v1 ←
      alloc.vec.Vec.push v
        ({
           stream,
           family := family1,
           unit,
           slot := i1,
           also,
           «name» := name1,
           copy := (some «at»),
           apart := false,
           len := 0#usize,
           start := 0#usize
         } : program.Region)
    ok (cont (iter1, v1))

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.drawn_as_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (name1 : (Std.Usize × Std.Usize)) (stream : program.Use)
  (family1 : program.Family) (unit : program.Unit) (also : Std.U32)
  («at» : Std.Usize) (further : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec program.Region)
  := do
  loop
    (fun (iter1, v1) => program.Program.drawn_as_loop1.body name1 stream
      family1 unit also «at» further iter1 v1)
    (iter, v)

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop body 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.drawn_as_loop2.body
  (ring : program.Ring) (count : Std.Usize) (len : Std.Usize) (known : Std.U32)
  («at» : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wire)) (program.Program × (alloc.vec.Vec
    program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ← «at» + i
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Region) self.plan.regions i1
    let i2 ← r.len + len
    let v := index_mut_back { r with len := i2 }
    let i3 ← «at» + i
    let (w, self1) ←
      program.Program.node
        { self with plan := { self.plan with regions := v } } ring count
        0#usize known (program.Op.Drawn i3 «from»)
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, self1, out1))

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.drawn_as_loop2
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (count : Std.Usize) (len : Std.Usize) (known : Std.U32)
  («at» : Std.Usize) («from» : Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result (program.Program × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, self1, out1) => program.Program.drawn_as_loop2.body ring count
      len known «at» «from» iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop body 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.drawn_as_loop3.body
  (ring : program.Ring) (count : Std.Usize) (len : Std.Usize) (known : Std.U32)
  («at» : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wire)) (program.Program × (alloc.vec.Vec
    program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ← «at» + i
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Region) self.plan.regions i1
    let i2 ← r.len + len
    let v := index_mut_back { r with len := i2 }
    let i3 ← «at» + i
    let (w, self1) ←
      program.Program.node
        { self with plan := { self.plan with regions := v } } ring count
        0#usize known (program.Op.Drawn i3 «from»)
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, self1, out1))

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]: loop 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.drawn_as_loop3
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (count : Std.Usize) (len : Std.Usize) (known : Std.U32)
  («at» : Std.Usize) («from» : Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result (program.Program × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, self1, out1) => program.Program.drawn_as_loop3.body ring count
      len known «at» «from» iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_as]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.drawn_as
  (self : program.Program) (stream : program.Use) (family1 : program.Family)
  (p : (program.Ring × Std.Usize)) (p1 : (program.Unit × Std.Usize))
  (p2 : (Std.Usize × Std.U32)) :
  Result (((alloc.vec.Vec program.Wire) × Std.Usize) × program.Program)
  := do
  let (ring, count) := p
  let (unit, len) := p1
  let (slot, also) := p2
  let b ←
    program.Family.Insts.CoreCmpPartialEqFamily.eq family1 program.Family.All
  let b1 ← program.binary ring
  let self1 ← program.Program.need self (b || (¬ b1))
  let b2 ←
    core.cmp.PartialEq.ne.trait_default program.Unit.Insts.CoreCmpPartialEqUnit
      unit program.Unit.Large
  let b3 ←
    program.Family.Insts.CoreCmpPartialEqFamily.eq family1 program.Family.All
  let self2 ← program.Program.need self1 (b2 || b3)
  let (known, self3) ← program.Program.knows self2 family1
  let «at» := alloc.vec.Vec.len self3.plan.regions
  let i := alloc.vec.Vec.len self3.plan.regions
  let at1 ←
    program.Program.drawn_as_loop0 { start := 0#usize, «end» := i }
      self3.plan.regions self3.name stream family1 unit slot also «at»
  let further ← program.members also
  let i1 := alloc.vec.Vec.len self3.plan.regions
  if at1 = i1
  then
    let v ←
      alloc.vec.Vec.push self3.plan.regions
        ({
           stream,
           family := family1,
           unit,
           slot,
           also,
           «name» := self3.name,
           copy := none,
           apart := false,
           len := 0#usize,
           start := 0#usize
         } : program.Region)
    let i2 := alloc.vec.Vec.len further
    let v1 ←
      program.Program.drawn_as_loop1 { start := 0#usize, «end» := i2 } v
        self3.name stream family1 unit also at1 further
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v1 at1
    let i3 := alloc.vec.Vec.len further
    let i4 ← 1#usize + i3
    let out := alloc.vec.Vec.with_capacity program.Wire i4
    let i5 := alloc.vec.Vec.len further
    let i6 ← 1#usize + i5
    let (self4, out1) ←
      program.Program.drawn_as_loop2 { start := 0#usize, «end» := i6 }
        { self3 with plan := { self3.plan with regions := v1 } } ring count len
        known at1 r.len out
    ok ((out1, at1), self4)
  else
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) self3.plan.regions at1
    let i2 := alloc.vec.Vec.len further
    let i3 ← 1#usize + i2
    let out := alloc.vec.Vec.with_capacity program.Wire i3
    let i4 := alloc.vec.Vec.len further
    let i5 ← 1#usize + i4
    let (self4, out1) ←
      program.Program.drawn_as_loop3 { start := 0#usize, «end» := i5 } self3
        ring count len known at1 r.len out
    ok ((out1, at1), self4)

/-- [seed_engine::program::number_bytes]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.number_bytes (n : Std.Usize) : Result Std.Usize := do
  if n <= 16#usize
  then ok 2#usize
  else if n <= 32#usize
       then ok 4#usize
       else ok 8#usize

/-- [seed_engine::program::pieces]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.pieces
  (ring : program.Ring) (count : Std.Usize) :
  Result (program.Unit × Std.Usize)
  := do
  match ring with
  | program.Ring.Bit =>
    let i ← core.num.Usize.div_ceil count 64#usize
    ok (program.Unit.Word, i)
  | program.Ring.Residue => ok (program.Unit.String, count)
  | program.Ring.K => let i ← 4#usize * count
                      ok (program.Unit.Word, i)
  | program.Ring.F => let i ← 11#usize * count
                      ok (program.Unit.String, i)
  | program.Ring.Z n =>
    let i ← program.number_bytes n
    ok (program.Unit.Number i, count)
  | program.Ring.L n =>
    let i ← program.number_bytes n
    let i1 ← 256#usize * count
    ok (program.Unit.Number i, i1)
  | program.Ring.P => ok (program.Unit.Prime, count)
  | program.Ring.Six => let i ← 6#usize * count
                        ok (program.Unit.Prime, i)
  | program.Ring.Short => ok (program.Unit.Short, count)
  | program.Ring.P26 => let i ← 26#usize * count
                        ok (program.Unit.Short, i)
  | program.Ring.Large => ok (program.Unit.Large, count)
  | program.Ring.Large6 => let i ← 6#usize * count
                           ok (program.Unit.Large, i)

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_in]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.drawn_in_loop.body
  (out : alloc.vec.Vec program.Wire) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← «at» + i
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) self.plan.regions i1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        out i
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Node) self.plan.nodes w
    let v := index_mut_back { n with slot := r.slot }
    ok (cont (iter1, { self with plan := { self.plan with nodes := v } }))

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_in]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.drawn_in_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec program.Wire) («at» : Std.Usize) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.drawn_in_loop.body out «at» iter1
      self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::drawn_in]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.drawn_in
  (self : program.Program) (stream : program.Use) (family1 : program.Family)
  (ring : program.Ring) (count : Std.Usize) (also : Std.U32) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  let p ← program.pieces ring count
  let i ← program.Program.slot_of self ring
  let ((out, «at»), self1) ←
    program.Program.drawn_as self stream family1 (ring, count) p (i, also)
  let i1 := alloc.vec.Vec.len out
  let self2 ←
    program.Program.drawn_in_loop { start := 0#usize, «end» := i1 } self1 out
      «at»
  ok (out, self2)

/-- [seed_engine::program::{seed_engine::program::Program}::tie]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.tie
  (self : program.Program) (side : program.Wire) :
  Result (program.Tie × program.Program)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes side
  let b ←
    program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Residue
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes side
  let self1 ← program.Program.need self (b && (n1.slot = 0#usize))
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ side ] : Array program.Wire
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v ← alloc.vec.Vec.push self1.plan.ties ret
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  ok (i1, { self1 with plan := { self1.plan with ties := v } })

/-- [seed_engine::program::{seed_engine::program::Program}::panel]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.panel
  (self : program.Program) (panel : Std.U32) (products : Bool) :
  Result program.Program
  := do
  let f ← lift (UScalar.cast .U32 self.plan.terms.f)
  let i ← core.num.U32.count_ones panel
  if products
  then let f1 ← 2#u32 * f
       program.Program.need self (i > f1)
  else program.Program.need self (i > f)

/-- [seed_engine::program::{seed_engine::program::Program}::here]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.here
  (self : program.Program) (w : program.Wire) : Result program.Program := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let i ← program.Program.slot_of self n1.ring
  program.Program.need self ((n.slot = i) || (n.slot = self.slot))

/-- [seed_engine::program::{seed_engine::program::Program}::starred]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.starred
  (self : program.Program) (x : program.Wire) (s : program.Wire)
  (ring : program.Ring) (count : Std.Usize) :
  Result (Std.Usize × program.Program)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes x
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring ring
  let (s1, same) ←
    if b
    then
      do
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.plan.nodes s
      let same1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq n1.ring ring
      ok (s, same1)
    else ok (s, false)
  let b1 ← core.num.Usize.is_multiple_of count 256#usize
  let whole : Bool ←
    if b1
    then
      do
      let i ← program.Program.count self s1
      core.num.Usize.is_multiple_of i 256#usize
    else ok false
  let sizes : Bool ←
    if whole
    then
      do
      let i ← program.Program.count self x
      let i1 ← 256#usize * i
      let i2 ← program.Program.count self s1
      let i3 ← i2 * count
      ok (i1 = i3)
    else ok false
  let lanes1 ← program.Program.count self s1
  let most ← 32#usize * 256#usize
  let one : Bool ←
    if count <= 256#usize
    then
      do
      let i ← program.Program.count self x
      if i = lanes1
      then
        let b2 ← core.num.Usize.is_multiple_of lanes1 256#usize
        if b2
        then ok (lanes1 <= most)
        else ok false
      else ok false
    else ok false
  let b2 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P
  let b3 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Large
  if same
  then
    if b2 || b3
    then
      let self1 ← program.Program.need self one
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self1.plan.nodes x
      if n1.sealed
      then
        let self2 ← program.Program.need self1 false
        let self3 ← program.Program.here self2 x
        let self4 ← program.Program.here self3 s1
        let i ← program.Program.ready self4 x
        let i1 ← program.Program.ready self4 s1
        let i2 ← program.larger i i1
        ok (i2, self4)
      else
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self1.plan.nodes s1
        let self2 ← program.Program.need self1 (¬ n2.sealed)
        let self3 ← program.Program.here self2 x
        let self4 ← program.Program.here self3 s1
        let i ← program.Program.ready self4 x
        let i1 ← program.Program.ready self4 s1
        let i2 ← program.larger i i1
        ok (i2, self4)
    else
      if sizes
      then
        let one1 ← program.binary ring
        let self1 ← program.Program.need self one1
        let n1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self1.plan.nodes x
        if n1.sealed
        then
          let self2 ← program.Program.need self1 false
          let self3 ← program.Program.here self2 x
          let self4 ← program.Program.here self3 s1
          let i ← program.Program.ready self4 x
          let i1 ← program.Program.ready self4 s1
          let i2 ← program.larger i i1
          ok (i2, self4)
        else
          let n2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Node) self1.plan.nodes s1
          let self2 ← program.Program.need self1 (¬ n2.sealed)
          let self3 ← program.Program.here self2 x
          let self4 ← program.Program.here self3 s1
          let i ← program.Program.ready self4 x
          let i1 ← program.Program.ready self4 s1
          let i2 ← program.larger i i1
          ok (i2, self4)
      else
        let self1 ← program.Program.need self false
        let n1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self1.plan.nodes x
        if n1.sealed
        then
          let self2 ← program.Program.need self1 false
          let self3 ← program.Program.here self2 x
          let self4 ← program.Program.here self3 s1
          let i ← program.Program.ready self4 x
          let i1 ← program.Program.ready self4 s1
          let i2 ← program.larger i i1
          ok (i2, self4)
        else
          let n2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Node) self1.plan.nodes s1
          let self2 ← program.Program.need self1 (¬ n2.sealed)
          let self3 ← program.Program.here self2 x
          let self4 ← program.Program.here self3 s1
          let i ← program.Program.ready self4 x
          let i1 ← program.Program.ready self4 s1
          let i2 ← program.larger i i1
          ok (i2, self4)
  else
    let self1 ← program.Program.need self false
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self1.plan.nodes x
    if n1.sealed
    then
      let self2 ← program.Program.need self1 false
      let self3 ← program.Program.here self2 x
      let self4 ← program.Program.here self3 s1
      let i ← program.Program.ready self4 x
      let i1 ← program.Program.ready self4 s1
      let i2 ← program.larger i i1
      ok (i2, self4)
    else
      let n2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self1.plan.nodes s1
      let self2 ← program.Program.need self1 (¬ n2.sealed)
      let self3 ← program.Program.here self2 x
      let self4 ← program.Program.here self3 s1
      let i ← program.Program.ready self4 x
      let i1 ← program.Program.ready self4 s1
      let i2 ← program.larger i i1
      ok (i2, self4)

/-- [seed_engine::program::checks]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.checks (ring : program.Ring) : Result Bool := do
  match ring with
  | program.Ring.Bit => ok false
  | program.Ring.Residue => ok false
  | program.Ring.K => ok false
  | program.Ring.F => ok false
  | program.Ring.Z _ => ok false
  | program.Ring.L _ => ok true
  | program.Ring.P => ok false
  | program.Ring.Six => ok true
  | program.Ring.Short => ok false
  | program.Ring.P26 => ok false
  | program.Ring.Large => ok false
  | program.Ring.Large6 => ok true

/-- [seed_engine::program::{seed_engine::program::Program}::shape]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.shape_loop0.body
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let all1 ← alloc.vec.Vec.push all w
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let all2 ← alloc.vec.Vec.push all1 w1
    ok (cont (iter1, all2))

/-- [seed_engine::program::{seed_engine::program::Program}::shape]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.shape_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (all : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => program.Program.shape_loop0.body v iter1 all1)
    (iter, all)

/-- [seed_engine::program::{seed_engine::program::Program}::shape]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.shape_loop1.body
  (all : alloc.vec.Vec program.Wire) (ring : program.Ring) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ready : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize) (program.Program × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ready))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring ring
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all i
    let i1 ← program.Program.count self w1
    let self1 ← program.Program.need self (b && (i1 = count))
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all i
    let self2 ← program.Program.here self1 w2
    let w3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all i
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self2.plan.nodes w3
    let w4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all 0#usize
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self2.plan.nodes w4
    let self3 ← program.Program.need self2 (n1.slot = n2.slot)
    let w5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all i
    let n3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self3.plan.nodes w5
    let self4 ← program.Program.need self3 (¬ n3.sealed)
    let w6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all i
    let i2 ← program.Program.ready self4 w6
    let ready1 ← program.larger ready i2
    ok (cont (iter1, self4, ready1))

/-- [seed_engine::program::{seed_engine::program::Program}::shape]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.shape_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (all : alloc.vec.Vec program.Wire) (ring : program.Ring) (count : Std.Usize)
  (ready : Std.Usize) :
  Result (program.Program × Std.Usize)
  := do
  loop
    (fun (iter1, self1, ready1) => program.Program.shape_loop1.body all ring
      count iter1 self1 ready1)
    (iter, self, ready)

/-- [seed_engine::program::{seed_engine::program::Program}::shape]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.shape
  (self : program.Program) (form : program.Form) :
  Result ((program.Ring × Std.Usize × Std.Usize) × program.Program)
  := do
  let i := alloc.vec.Vec.len form.products
  let all ←
    program.Program.shape_loop0 { start := 0#usize, «end» := i } form.products
      (alloc.vec.Vec.new program.Wire)
  let all1 ←
    match form.linear with
    | none => ok all
    | some w => alloc.vec.Vec.push all w
  let b ← alloc.vec.Vec.is_empty Global all1
  if b
  then ok ((program.Ring.Bit, 0#usize, 0#usize), { self with refused := true })
  else
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all1 0#usize
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all1 0#usize
    let count ← program.Program.count self w1
    let b1 ← program.checks n.ring
    let self1 ← program.Program.need self (¬ b1)
    let (self2, ready) ←
      match form.star with
      | none => ok (self1, 0#usize)
      | some p =>
        do
        let (x, s) := p
        let (ready1, self3) ← program.Program.starred self1 x s n.ring count
        ok (self3, ready1)
    let i1 := alloc.vec.Vec.len all1
    let (self3, ready1) ←
      program.Program.shape_loop1 { start := 0#usize, «end» := i1 } self2 all1
        n.ring count ready
    ok ((n.ring, count, ready1), self3)

/-- [seed_engine::program::{seed_engine::program::Program}::send]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.send
  (self : program.Program) («at» : Std.Usize) (form : program.Form) :
  Result ((Option Std.Usize) × program.Program)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let slot ← program.Program.slot_of self s.ring
  let (o, slot1) ←
    match form.linear with
    | none => ok (none, slot)
    | some w =>
      do
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.plan.nodes w
      ok (some w, n.slot)
  let b ← alloc.vec.Vec.is_empty Global form.products
  let slot2 ←
    if b
    then ok slot1
    else
      do
      let (w, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (program.Wire × program.Wire)) form.products 0#usize
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.plan.nodes w
      ok n.slot
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let slot3 ←
    match s1.dot with
    | none => ok slot2
    | some dot =>
      do
      let i := dot.left.wire
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.plan.nodes i
      ok n.slot
  let (step, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self.plan.steps «at»
  let b1 ← program.Ring.whole step.ring
  let small1 : Bool ←
    if b1
    then ok false
    else
      core.cmp.PartialEq.ne.trait_default
        program.Ring.Insts.CoreCmpPartialEqRing step.ring program.Ring.P
  let fits : Bool ←
    if small1
    then
      do
      let b2 ←
        core.cmp.PartialEq.ne.trait_default
          program.Ring.Insts.CoreCmpPartialEqRing step.ring
          program.Ring.Residue
      if b2
      then ok true
      else
        let b3 ←
          program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind
            program.Kind.Open
        if b3
        then ok true
        else ok self.follows
    else ok false
  let f ← program.Form.Insts.CoreCloneClone.clone { form with linear := o }
  let (b2, o1) ←
    if self.plan.terms.slots > 1#usize
    then
      if self.packs
      then
        do
        let o2 ←
          if fits
          then
            if step.senders = self.plan.parties.preparers
            then
              do
              let b3 ←
                core.cmp.PartialEq.ne.trait_default
                  program.Ring.Insts.CoreCmpPartialEqRing step.ring
                  program.Ring.Large
              if b3
              then ok (some slot3)
              else ok step.packed
            else ok step.packed
          else ok step.packed
        ok (true, o2)
      else ok (false, step.packed)
    else ok (self.packs, step.packed)
  let v :=
    index_mut_back { step with form := (some f), packed := o1, slot := slot3 }
  let b3 ←
    program.firm.Program.spans
      { self with plan := { self.plan with steps := v }, packs := b2 } slot3
  let v1 ←
    if b3
    then ok v
    else
      do
      let (s2, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          program.Step) v «at»
      ok (index_mut_back1 { s2 with packed := none })
  let step1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step) v1
      «at»
  let packed := core.option.Option.is_some step1.packed
  let whole ← program.Ring.whole step1.ring
  let self1 ←
    program.Program.need
      { self with plan := { self.plan with steps := v1 }, packs := b2 }
      ((packed || (slot3 = 0#usize)) || (self.follows && (¬ whole)))
  match step1.mask with
  | none => ok (some slot3, self1)
  | some mask =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self1.plan.nodes mask
    let self2 ← program.Program.need self1 (n.slot = slot3)
    ok (some slot3, self2)

/-- [seed_engine::program::{seed_engine::program::Form}::multiplies]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Form.multiplies (self : program.Form) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.products
  if b
  then ok (core.option.Option.is_some self.star)
  else ok true

/-- [seed_engine::program::{seed_engine::program::Program}::opened]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.opened
  (self : program.Program) (form : program.Form) (panel : Std.U32)
  (after : Std.Usize) (rule1 : Std.U64) :
  Result ((program.Place × program.Public) × program.Program)
  := do
  let ((ring, count, ready), self1) ← program.Program.shape self form
  let b ← program.Form.multiplies form
  let self2 ← program.Program.panel self1 panel b
  let i ← program.larger ready after
  let round ← i + 1#usize
  let («at», self3) ←
    program.Program.step self2 round program.Kind.Open ring count panel
  let («public», self4) ← program.Program.shown self3 ring count round false
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self4.plan.steps «at»
  let v := index_mut_back { s with «public» := (some «public») }
  let (slot, self5) ←
    program.Program.send { self4 with plan := { self4.plan with steps := v } }
      «at» form
  let l ←
    program.Line.plain (ring, count) form (none, some «public») slot rule1
  let v1 ← alloc.vec.Vec.push self5.plan.lines l
  ok ((«at», «public»), { self5 with plan := { self5.plan with lines := v1 } })

/-- [seed_engine::program::{seed_engine::program::Program}::apart]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.apart
  (self : program.Program) (stream : program.Use) (ring : program.Ring)
  (count : Std.Usize) (slot : Std.Usize) (copy : Option Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let (unit, len) ← program.pieces ring count
  let v ←
    alloc.vec.Vec.push self.plan.regions
      ({
         stream,
         family := program.Family.All,
         unit,
         slot,
         also := 0#u32,
         «name» := self.name,
         copy,
         apart := true,
         len,
         start := 0#usize
       } : program.Region)
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  let (out, self1) ←
    program.Program.node { self with plan := { self.plan with regions := v } }
      ring count 0#usize 0#u32 (program.Op.Drawn i1 0#usize)
  let (n, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Node) self1.plan.nodes out
  let v1 := index_mut_back { n with slot }
  ok (out, { self1 with plan := { self1.plan with nodes := v1 } })

/-- [seed_engine::program::alike]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.alike (a : program.Ring) (b : program.Ring) : Result Bool := do
  let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq a b
  if b1
  then ok true
  else
    match a with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok false
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z _ =>
      match b with
      | program.Ring.Bit => ok false
      | program.Ring.Residue => ok false
      | program.Ring.K => ok false
      | program.Ring.F => ok false
      | program.Ring.Z _ => ok true
      | program.Ring.L _ => ok false
      | program.Ring.P => ok false
      | program.Ring.Six => ok false
      | program.Ring.Short => ok false
      | program.Ring.P26 => ok false
      | program.Ring.Large => ok false
      | program.Ring.Large6 => ok false
    | program.Ring.L _ => ok false
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok false
    | program.Ring.Large6 => ok false

/-- [seed_engine::program::{seed_engine::program::Program}::sorted]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.sorted_loop.body
  (self : program.Program) (among : Slice Std.Usize) (small1 : program.Ring)
  (ring : program.Ring) (pack : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (of_small : alloc.vec.Vec Std.Usize)
  (of_whole : alloc.vec.Vec Std.Usize) (groups : Std.Usize)
  (single : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize)
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (of_small, of_whole, groups, single))
  | some k1 =>
    let i ← Slice.index_usize among k1
    let i1 ← Slice.index_usize among k1
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i1
    let b ← program.alike line.ring small1
    if b
    then
      let of_small1 ← alloc.vec.Vec.push of_small i
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq small1 program.Ring.Large
      let (groups1, single1) ←
        if b1
        then
          do
          let i2 := alloc.vec.Vec.len line.form.products
          let i3 ← line.count * i2
          let single2 ← single + i3
          ok (groups, single2)
        else
          do
          let i2 ← core.num.Usize.div_ceil line.count pack
          let i3 := alloc.vec.Vec.len line.form.products
          let i4 ← i2 * i3
          let groups2 ← groups + i4
          ok (groups2, single)
      let i2 ← program.Line.joined line
      let single2 ← single1 + i2
      match line.form.star with
      | none => ok (cont (iter1, of_small1, of_whole, groups1, single2))
      | some p =>
        let (_, s) := p
        let i3 ← program.Program.count self s
        let single3 ← single2 + i3
        ok (cont (iter1, of_small1, of_whole, groups1, single3))
    else
      let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq line.ring ring
      if b1
      then
        let of_whole1 ← alloc.vec.Vec.push of_whole i
        let i2 := alloc.vec.Vec.len line.form.products
        let i3 ← line.count * i2
        let single1 ← single + i3
        ok (cont (iter1, of_small, of_whole1, groups, single1))
      else ok (cont (iter1, of_small, of_whole, groups, single))

/-- [seed_engine::program::{seed_engine::program::Program}::sorted]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.sorted_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (among : Slice Std.Usize) (small1 : program.Ring) (ring : program.Ring)
  (pack : Std.Usize) (of_small : alloc.vec.Vec Std.Usize)
  (of_whole : alloc.vec.Vec Std.Usize) (groups : Std.Usize)
  (single : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize ×
    Std.Usize)
  := do
  loop
    (fun (iter1, of_small1, of_whole1, groups1, single1) =>
      program.Program.sorted_loop.body self among small1 ring pack iter1
      of_small1 of_whole1 groups1 single1)
    (iter, of_small, of_whole, groups, single)

/-- [seed_engine::program::{seed_engine::program::Program}::sorted]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.sorted
  (self : program.Program) (among : Slice Std.Usize) (small1 : program.Ring)
  (ring : program.Ring) (pack : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize ×
    Std.Usize)
  := do
  let i := Slice.len among
  program.Program.sorted_loop { start := 0#usize, «end» := i } self among
    small1 ring pack (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new
    Std.Usize) 0#usize 0#usize

/-- [seed_engine::program::spread::{seed_engine::program::Program}::in_slot]: loop body 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.spread.Program.in_slot_loop.body
  (self : program.Program) (lines : Slice Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize lines i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i1
    let i2 ← lift (core.option.Option.unwrap_or l.slot 0#usize)
    if i2 = slot
    then
      let i3 ← Slice.index_usize lines i
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::program::spread::{seed_engine::program::Program}::in_slot]: loop 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.program.spread.Program.in_slot_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (lines : Slice Std.Usize) (slot : Std.Usize) (out : alloc.vec.Vec Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.spread.Program.in_slot_loop.body self lines
      slot iter1 out1)
    (iter, out)

/-- [seed_engine::program::spread::{seed_engine::program::Program}::in_slot]:
    Source: 'seed-engine/src/program/spread.rs' -/
def _root_.seed_engine.program.spread.Program.in_slot
  (self : program.Program) (lines : Slice Std.Usize) (slot : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len lines
  program.spread.Program.in_slot_loop { start := 0#usize, «end» := i } self
    lines slot (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::program::cut_in]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.cut_in_loop.body
  (len : Std.Usize) (left : Std.Usize) (b : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if b > 2#usize
  then
    let i ← b - 1#usize
    let i1 ← lift (UScalar.cast .U32 left)
    let i2 ← core.num.Usize.saturating_pow i i1
    if i2 >= len
    then let b1 ← b - 1#usize
         ok (cont b1)
    else ok (done b)
  else ok (done b)

/-- [seed_engine::program::cut_in]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.cut_in_loop
  (len : Std.Usize) (left : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  loop
    (fun b1 => program.cut_in_loop.body len left b1)
    b

/-- [seed_engine::program::cut_in]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.cut_in
  (len : Std.Usize) (left : Std.Usize) : Result Std.Usize := do
  let b ← if len > 8#usize
          then ok 8#usize
          else ok len
  program.cut_in_loop len left b

/-- [seed_engine::program::SPLIT]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.program.SPLIT : Std.Usize := 64#usize

/-- [seed_engine::program::{seed_engine::program::Program}::eights]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.eights_loop.body
  (levels : Std.Usize) (blocks : alloc.vec.Vec Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (alloc.vec.Vec
    Std.Usize))
  := do
  if len > 1#usize
  then
    let i := alloc.vec.Vec.len blocks
    let i1 ← lift (core.num.Usize.saturating_sub levels i)
    let b ← program.cut_in len i1
    let blocks1 ← alloc.vec.Vec.push blocks b
    let len1 ← core.num.Usize.div_ceil len b
    ok (cont (blocks1, len1))
  else ok (done blocks)

/-- [seed_engine::program::{seed_engine::program::Program}::eights]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.eights_loop
  (levels : Std.Usize) (blocks : alloc.vec.Vec Std.Usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (blocks1, len1) => program.Program.eights_loop.body levels blocks1
      len1)
    (blocks, len)

/-- [seed_engine::program::{seed_engine::program::Program}::eights]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.eights
  (self : program.Program) (ring : program.Ring) (pack : Std.Usize)
  (p : (Std.Usize × Std.Usize)) (levels : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  let (groups, single) := p
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.K
  let i ← core.num.Usize.div_ceil groups 8#usize
  if self.plan.parties.folds
  then
    let i1 ← groups + single
    if i1 > 0#usize
    then
      let first ←
        if groups > 0#usize
        then ok 8#usize
        else if single >= 8#usize
             then ok 8#usize
             else single + 1#usize
      let s ← core.num.Usize.div_ceil groups first
      let i2 ← single + 1#usize
      let rest ← core.num.Usize.div_ceil i2 first
      let blocks ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.Usize) first
      let (blocks1, split, s1, rest1) ←
        if (self.plan.parties.folds && b) && (i >= program.SPLIT)
        then
          do
          let s2 ← core.num.Usize.div_ceil s 8#usize
          let rest2 ← core.num.Usize.div_ceil rest 8#usize
          let blocks2 ← alloc.vec.Vec.push blocks 8#usize
          ok (blocks2, true, s2, rest2)
        else ok (blocks, false, s, rest)
      let i3 ← pack * s1
      let len ← i3 + rest1
      let blocks2 ← program.Program.eights_loop levels blocks1 len
      ok (blocks2, split)
    else
      ok (alloc.vec.Vec.new Std.Usize, (self.plan.parties.folds && b) && (i >=
        program.SPLIT))
  else
    ok (alloc.vec.Vec.new Std.Usize, (self.plan.parties.folds && b) && (i >=
      program.SPLIT))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::dot_ready]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.dot_ready
  (self : program.Program) (dot : Option program.Dot) : Result Std.Usize := do
  match dot with
  | none => ok 0#usize
  | some dot1 =>
    let i ← program.Program.ready self dot1.left.wire
    let i1 ← program.Program.ready self dot1.right.wire
    program.larger i i1

/-- [seed_engine::program::runs::{seed_engine::program::Program}::shown_if]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.shown_if
  (self : program.Program) (p : Option program.Public) : Result Std.Usize := do
  match p with
  | none => ok 0#usize
  | some p1 => program.Program.ready_public self p1

/-- [seed_engine::program::runs::{seed_engine::program::Program}::ready_if]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.ready_if
  (self : program.Program) (w : Option program.Wire) : Result Std.Usize := do
  match w with
  | none => ok 0#usize
  | some w1 => program.Program.ready self w1

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_stands]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.line_stands_loop0.body
  (self : program.Program) (v : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let i ← program.Program.ready self w
    let out1 ← program.larger out i
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_stands]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.line_stands_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (v : alloc.vec.Vec program.Wire) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.runs.Program.line_stands_loop0.body self v
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_stands]: loop body 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.line_stands_loop1.body
  (self : program.Program) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let i ← program.Program.ready self left
    let i1 ← program.Program.ready self right
    let i2 ← program.larger i i1
    let out1 ← program.larger out i2
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_stands]: loop 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.line_stands_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.runs.Program.line_stands_loop1.body self v
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_stands]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.line_stands
  (self : program.Program) (line : program.Line) : Result Std.Usize := do
  let i ← program.runs.Program.ready_if self line.form.linear
  let i1 ← program.runs.Program.ready_if self line.wire
  let out ← program.larger i i1
  let i2 ← program.runs.Program.shown_if self line.public
  let i3 ← program.runs.Program.dot_ready self line.dot
  let i4 ← program.larger i2 i3
  let out1 ← program.larger out i4
  let out2 ←
    match line.form.star with
    | none => ok out1
    | some p =>
      do
      let (x, s) := p
      let i5 ← program.Program.ready self x
      let i6 ← program.Program.ready self s
      let i7 ← program.larger i5 i6
      program.larger out1 i7
  let i5 := alloc.vec.Vec.len line.parts
  let out3 ←
    program.runs.Program.line_stands_loop0 { start := 0#usize, «end» := i5 }
      self line.parts out2
  let i6 := alloc.vec.Vec.len line.form.products
  program.runs.Program.line_stands_loop1 { start := 0#usize, «end» := i6 } self
    line.form.products out3

/-- [seed_engine::program::runs::{seed_engine::program::Program}::stands]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.stands_loop.body
  (self : program.Program) (lines : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize lines i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i1
    let i2 ← program.runs.Program.line_stands self l
    let out1 ← program.larger out i2
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::stands]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.stands_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (lines : Slice Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.runs.Program.stands_loop.body self lines
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::stands]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.stands
  (self : program.Program) (lines : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len lines
  program.runs.Program.stands_loop { start := 0#usize, «end» := i } self lines
    0#usize

/-- [seed_engine::program::runs::product_of]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.product_of_loop.body
  (list : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list i
    let out1 ← out * i1
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::product_of]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.product_of_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.runs.product_of_loop.body list iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::product_of]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.product_of (list : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len list
  program.runs.product_of_loop { start := 0#usize, «end» := i } list 1#usize

/-- [seed_engine::program::runs::least]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.least_loop0.body
  (n : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let s := alloc.vec.Vec.deref out
  let i ← program.runs.product_of s
  if i <= n
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) out
        0#usize
    let i2 ← i1 + 1#usize
    let i3 := alloc.vec.Vec.len out
    let out1 ← alloc.vec.from_elem core.clone.CloneUsize i2 i3
    ok (cont out1)
  else ok (done out)

/-- [seed_engine::program::runs::least]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.least_loop0
  (n : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun out1 => program.runs.least_loop0.body n out1)
    out

/-- [seed_engine::program::runs::least]: loop body 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.least_loop1.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) out
        i
    if i1 > 2#usize
    then
      let s := alloc.vec.Vec.deref out
      let i2 ← program.runs.product_of s
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          out i
      let i4 ← i2 / i3
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          out i
      let i6 ← i5 - 1#usize
      let i7 ← i4 * i6
      if i7 > n
      then
        let (i8, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) out i
        let i9 ← i8 - 1#usize
        let out1 := index_mut_back i9
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::program::runs::least]: loop 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.least_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.runs.least_loop1.body n iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::least]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.least
  (n : Std.Usize) (levels : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← lift (core.num.Usize.leading_zeros n)
  let i1 ← core.num.Usize.BITS - i
  let most ← lift (UScalar.cast .Usize i1)
  let i2 ← core.num.Usize.div_ceil most 3#usize
  let levels1 ← if levels < most
                then ok levels
                else ok most
  let i3 ← program.larger i2 levels1
  let out ← alloc.vec.from_elem core.clone.CloneUsize 2#usize i3
  let out1 ← program.runs.least_loop0 n out
  let i4 := alloc.vec.Vec.len out1
  program.runs.least_loop1 { start := 0#usize, «end» := i4 } n out1

/-- [seed_engine::program::{seed_engine::program::Program}::masked_in]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.masked_in_loop.body
  («at» : Std.Usize) (known : Std.U32) (ring : program.Ring)
  (count : Std.Usize) (round : Std.Usize) (masks : alloc.vec.Vec program.Wire)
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
  (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keys.Terms ×
    program.Parties × (alloc.vec.Vec program.Node) × (alloc.vec.Vec
    program.Step) × (alloc.vec.Vec program.Shown) × (alloc.vec.Vec
    program.Line) × (alloc.vec.Vec program.Region) × (alloc.vec.Vec
    (alloc.vec.Vec program.Wire)) × (alloc.vec.Vec program.Numbers) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize × (Option program.Link) ×
    Std.Usize × (alloc.vec.Vec program.Folds) × Bool × (alloc.vec.Vec
    program.runs.Checked) × Bool × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) ×
    (Option program.firm.Firm) × (Option program.sealed.Seals) × Std.Usize ×
    Bool × Bool × (Std.Usize × Std.Usize) × program.runs.Growth × (Option
    Std.Usize) × Bool × Bool × (alloc.vec.Vec program.Wire)) (keys.Terms ×
    program.Parties × (alloc.vec.Vec program.Node) × (alloc.vec.Vec
    program.Step) × (alloc.vec.Vec program.Shown) × (alloc.vec.Vec
    program.Line) × (alloc.vec.Vec program.Region) × (alloc.vec.Vec
    (alloc.vec.Vec program.Wire)) × (alloc.vec.Vec program.Numbers) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize × (Option program.Link) ×
    Std.Usize × (alloc.vec.Vec program.Folds) × Bool × (alloc.vec.Vec
    program.runs.Checked) × Bool × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) ×
    (Option program.firm.Firm) × (Option program.sealed.Seals) × Std.Usize ×
    Bool × Bool × (Std.Usize × Std.Usize) × program.runs.Growth × (Option
    Std.Usize) × Bool × Bool × (alloc.vec.Vec program.Wire)))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none =>
    ok (done (t, p, v, v1, v2, v3, v4, v5, v6, v7, i, i1, o, i2, v8, b, v9, b1,
      v10, o1, o2, i3, b2, b3, p1, g, o3, b4, b5, out))
  | some i4 =>
    let (w, self) ←
      program.Program.node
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
        } ring count round known program.Op.Shown
    let out1 ← alloc.vec.Vec.push out w
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        masks i4
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w1
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        out1 i4
    let (n1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Node) self.plan.nodes w2
    if i4 > 0#usize
    then
      let (s, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          program.Step) self.plan.steps «at»
      let w3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Wire) masks i4
      let w4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Wire) out1 i4
      let v11 ← alloc.vec.Vec.push s.also (w3, w4)
      let v12 := index_mut_back1 { s with also := v11 }
      let v13 := index_mut_back { n1 with slot := n.slot }
      ok (cont (iter1, self.plan.terms, self.plan.parties, v13, v12,
        self.plan.publics, self.plan.lines, self.plan.regions, self.plan.ties,
        self.plan.numbers, self.plan.factors, self.plan.factors_ready,
        self.plan.own_wires, self.plan.link, self.plan.weighed,
        self.plan.folds, self.plan.run, self.plan.checks, self.plan.covered,
        self.plan.rounds, self.plan.firm, self.plan.seals, self.slot,
        self.follows, self.packs, self.name, self.growth, self.wide,
        self.hides, self.refused, out1))
    else
      let v11 := index_mut_back { n1 with slot := n.slot }
      ok (cont (iter1, self.plan.terms, self.plan.parties, v11,
        self.plan.steps, self.plan.publics, self.plan.lines, self.plan.regions,
        self.plan.ties, self.plan.numbers, self.plan.factors,
        self.plan.factors_ready, self.plan.own_wires, self.plan.link,
        self.plan.weighed, self.plan.folds, self.plan.run, self.plan.checks,
        self.plan.covered, self.plan.rounds, self.plan.firm, self.plan.seals,
        self.slot, self.follows, self.packs, self.name, self.growth, 
        self.wide, self.hides, self.refused, out1))

/-- [seed_engine::program::{seed_engine::program::Program}::masked_in]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.masked_in_loop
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
  («at» : Std.Usize) (known : Std.U32) (ring : program.Ring)
  (count : Std.Usize) (round : Std.Usize) (masks : alloc.vec.Vec program.Wire)
  (out : alloc.vec.Vec program.Wire) :
  Result (keys.Terms × program.Parties × (alloc.vec.Vec program.Node) ×
    (alloc.vec.Vec program.Step) × (alloc.vec.Vec program.Shown) ×
    (alloc.vec.Vec program.Line) × (alloc.vec.Vec program.Region) ×
    (alloc.vec.Vec (alloc.vec.Vec program.Wire)) × (alloc.vec.Vec
    program.Numbers) × (alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize ×
    (Option program.Link) × Std.Usize × (alloc.vec.Vec program.Folds) × Bool ×
    (alloc.vec.Vec program.runs.Checked) × Bool × (alloc.vec.Vec (alloc.vec.Vec
    Std.Usize)) × (Option program.firm.Firm) × (Option program.sealed.Seals) ×
    Std.Usize × Bool × Bool × (Std.Usize × Std.Usize) × program.runs.Growth ×
    (Option Std.Usize) × Bool × Bool × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, t1, p2, v11, v12, v13, v14, v15, v16, v17, v18, i4, i5, o4,
      i6, v19, b6, v20, b7, v21, o5, o6, i7, b8, b9, p3, g1, o7, b10, b11,
      out1) => program.Program.masked_in_loop.body «at» known ring count round
      masks iter1 t1 p2 v11 v12 v13 v14 v15 v16 v17 v18 i4 i5 o4 i6 v19 b6 v20
      b7 v21 o5 o6 i7 b8 b9 p3 g1 o7 b10 b11 out1)
    (iter, t, p, v, v1, v2, v3, v4, v5, v6, v7, i, i1, o, i2, v8, b, v9, b1,
      v10, o1, o2, i3, b2, b3, p1, g, o3, b4, b5, out)

/-- [seed_engine::program::{seed_engine::program::Program}::masked_in]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.masked_in
  (self : program.Program) («at» : Std.Usize) (family1 : program.Family)
  (known : Std.U32) (also : Std.U32) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let (masks, self1) ←
    program.Program.drawn_in self program.Use.Mask family1 s.ring s1.count also
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      masks 0#usize
  let (s3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self1.plan.steps «at»
  let v := index_mut_back { s3 with mask := (some w) }
  let (p, self2) ←
    program.Program.shown { self1 with plan := { self1.plan with steps := v } }
      s.ring s1.count s2.round false
  let (s4, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self2.plan.steps «at»
  let i := alloc.vec.Vec.len masks
  let v1 := index_mut_back1 { s4 with «public» := (some p) }
  let (t, p1, v2, v3, v4, v5, v6, v7, v8, v9, i1, i2, o, i3, v10, b, v11, b1,
    v12, o1, o2, i4, b2, b3, p2, g, o3, b4, b5, out) ←
    program.Program.masked_in_loop { start := 0#usize, «end» := i }
      self2.plan.terms self2.plan.parties self2.plan.nodes v1
      self2.plan.publics self2.plan.lines self2.plan.regions self2.plan.ties
      self2.plan.numbers self2.plan.factors self2.plan.factors_ready
      self2.plan.own_wires self2.plan.link self2.plan.weighed self2.plan.folds
      self2.plan.run self2.plan.checks self2.plan.covered self2.plan.rounds
      self2.plan.firm self2.plan.seals self2.slot self2.follows self2.packs
      self2.name self2.growth self2.wide self2.hides self2.refused «at» known
      s.ring s1.count s2.round masks (alloc.vec.Vec.new program.Wire)
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      out 0#usize
  let (s5, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) v3 «at»
  let v13 := index_mut_back2 { s5 with out := (some w1) }
  ok (out,
    {
      plan :=
        {
          terms := t,
          parties := p1,
          nodes := v2,
          steps := v13,
          publics := v4,
          lines := v5,
          regions := v6,
          ties := v7,
          numbers := v8,
          factors := v9,
          factors_ready := i1,
          own_wires := i2,
          link := o,
          weighed := i3,
          folds := v10,
          run := b,
          checks := v11,
          covered := b1,
          rounds := v12,
          firm := o1,
          seals := o2
        },
      slot := i4,
      follows := b2,
      packs := b3,
      «name» := p2,
      growth := g,
      wide := o3,
      hides := b4,
      refused := b5
    })

/-- [seed_engine::program::{seed_engine::program::Program}::masked]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.masked
  (self : program.Program) («at» : Std.Usize) (family1 : program.Family)
  (known : Std.U32) :
  Result (program.Wire × program.Program)
  := do
  let (v, self1) ← program.Program.masked_in self «at» family1 known 0#u32
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire) v
      0#usize
  ok (w, self1)

/-- [seed_engine::program::{seed_engine::program::Program}::place_regions]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.place_regions_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (ends : Array Std.Usize 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Region) × (Array Std.Usize 6#usize)) (alloc.vec.Vec
    program.Region))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v i
    match r.copy with
    | none =>
      let (r1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          program.Region) v i
      let i1 := read_discriminant r1.stream
      let i2 ← lift (IScalar.hcast .Usize i1)
      let i3 ← Array.index_usize ends i2
      let i4 ← program.Unit.blocks r1.unit r1.len
      let i5 := read_discriminant r1.stream
      let i6 ← lift (IScalar.hcast .Usize i5)
      let i7 ← Array.index_usize ends i6
      let i8 ← i7 + i4
      let a ← Array.update ends i6 i8
      let v1 := index_mut_back { r1 with start := i3 }
      ok (cont (iter1, v1, a))
    | some first =>
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Region) v first
      let (r2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          program.Region) v i
      let v1 := index_mut_back { r2 with start := r1.start }
      ok (cont (iter1, v1, ends))

/-- [seed_engine::program::{seed_engine::program::Program}::place_regions]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.place_regions_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (ends : Array Std.Usize 6#usize) :
  Result (alloc.vec.Vec program.Region)
  := do
  loop
    (fun (iter1, v1, ends1) => program.Program.place_regions_loop.body iter1 v1
      ends1)
    (iter, v, ends)

/-- [seed_engine::program::{seed_engine::program::Program}::place_regions]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.place_regions
  (self : program.Program) : Result program.Program := do
  let ends := Array.repeat 6#usize 0#usize
  let i := alloc.vec.Vec.len self.plan.regions
  let v ←
    program.Program.place_regions_loop { start := 0#usize, «end» := i }
      self.plan.regions ends
  ok { self with plan := { self.plan with regions := v } }

/-- [seed_engine::program::parts::{seed_engine::program::Program}::in_parts]:
    Source: 'seed-engine/src/program/parts.rs' -/
def _root_.seed_engine.program.parts.Program.in_parts
  (self : program.Program) : Result program.Program := do
  let self1 ←
    program.Program.need self ((¬ self.plan.run) &&
      (self.plan.parties.outsiders = 0#u32))
  let b ← program.firm.Plan.is_firm self1.plan
  let self2 ← program.Program.need self1 (¬ b)
  ok { self2 with hides := true }

/-- [seed_engine::program::parts::{seed_engine::program::Program}::may_hide]:
    Source: 'seed-engine/src/program/parts.rs' -/
def _root_.seed_engine.program.parts.Program.may_hide
  (self : program.Program) («at» : Std.Usize) : Result Bool := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let b ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Kept
  let gate : Bool ←
    if b
    then
      do
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Bit
      if b1
      then
        if step.read
        then ok false
        else alloc.vec.Vec.is_empty Global step.also
      else ok false
    else ok false
  match step.out with
  | none => ok false
  | some w =>
    if gate
    then
      let b1 := core.option.Option.is_some step.form
      if b1
      then
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.plan.nodes w
        ok (¬ n.output)
      else ok false
    else ok false

/-- [seed_engine::program::parts::lightest]: loop body 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.parts.lightest_loop.body
  (bytes : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (part : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some k1 =>
    let i ← Slice.index_usize bytes k1
    let i1 ← Slice.index_usize bytes part
    if i < i1
    then ok (cont (iter1, k1))
    else ok (cont (iter1, part))

/-- [seed_engine::program::parts::lightest]: loop 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.program.parts.lightest_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.Usize)
  (part : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, part1) => program.parts.lightest_loop.body bytes iter1 part1)
    (iter, part)

/-- [seed_engine::program::parts::lightest]:
    Source: 'seed-engine/src/program/parts.rs' -/
def _root_.seed_engine.program.parts.lightest (bytes : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len bytes
  program.parts.lightest_loop { start := 1#usize, «end» := i } bytes 0#usize

/-- [seed_engine::program::parts::{seed_engine::program::Program}::picked]: loop body 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.parts.Program.picked_loop.body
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
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.Usize)
  (picked : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (Std.Usize × Std.Usize))) ((alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (Std.Usize × Std.Usize))))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (bytes, picked))
  | some i4 =>
    let i5 ← r - 1#usize
    let v11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v10 i5
    let «at» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v11
        i4
    let s := alloc.vec.Vec.deref bytes
    let part ← program.parts.lightest s
    let b6 ←
      program.parts.Program.may_hide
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
        } «at»
    if b6
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) v1 «at»
      let i6 ← program.Step.size s1
      let (i7, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) bytes part
      let i8 ← i7 + i6
      let picked1 ← alloc.vec.Vec.push picked («at», part)
      let bytes1 := index_mut_back i8
      ok (cont (iter1, bytes1, picked1))
    else ok (cont (iter1, bytes, picked))

/-- [seed_engine::program::parts::{seed_engine::program::Program}::picked]: loop 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.program.parts.Program.picked_loop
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
  (r : Std.Usize) (bytes : alloc.vec.Vec Std.Usize)
  (picked : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, bytes1, picked1) => program.parts.Program.picked_loop.body t p
      v v1 v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 i3 b2 b3 p1 g o3 b4
      b5 r iter1 bytes1 picked1)
    (iter, bytes, picked)

/-- [seed_engine::program::parts::{seed_engine::program::Program}::picked]:
    Source: 'seed-engine/src/program/parts.rs' -/
def _root_.seed_engine.program.parts.Program.picked
  (self : program.Program) (r : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let bytes ← alloc.vec.from_elem core.clone.CloneUsize 0#usize count
  let i ← r - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.rounds i
  let i1 := alloc.vec.Vec.len v
  program.parts.Program.picked_loop { start := 0#usize, «end» := i1 }
    self.plan.terms self.plan.parties self.plan.nodes self.plan.steps
    self.plan.publics self.plan.lines self.plan.regions self.plan.ties
    self.plan.numbers self.plan.factors self.plan.factors_ready
    self.plan.own_wires self.plan.link self.plan.weighed self.plan.folds
    self.plan.run self.plan.checks self.plan.covered self.plan.rounds
    self.plan.firm self.plan.seals self.slot self.follows self.packs 
    self.name self.growth self.wide self.hides self.refused r bytes
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [seed_engine::program::parts::arc]: loop body 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.parts.arc_loop.body
  (all : Slice Std.Usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let i2 := Slice.len all
    let i3 ← i1 % i2
    let i4 ← Slice.index_usize all i3
    let i5 ← 1#u32 <<< i4
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [seed_engine::program::parts::arc]: loop 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.program.parts.arc_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (first : Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.parts.arc_loop.body all first iter1 out1)
    (iter, out)

/-- [seed_engine::program::parts::arc]:
    Source: 'seed-engine/src/program/parts.rs' -/
@[reducible]
def _root_.seed_engine.program.parts.arc
  (all : Slice Std.Usize) (first : Std.Usize) (d : Std.Usize) :
  Result Std.U32
  := do
  program.parts.arc_loop { start := 0#usize, «end» := d } all first 0#u32

/-- [seed_engine::program::parts::{seed_engine::program::Program}::cut_round]: loop body 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.parts.Program.cut_round_loop.body
  (d : Std.Usize) (r : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (count : Std.Usize) (picked : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Step)) (alloc.vec.Vec program.Step))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let («at», part) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) picked i
    let s := alloc.vec.Vec.deref all
    let i1 ← r * count
    let i2 ← i1 + part
    let i3 ← i2 * d
    let i4 ← program.parts.arc s i3 d
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Step) v «at»
    let v1 := index_mut_back { s1 with unseen := i4 }
    let (s2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Step) v1 «at»
    let v2 := index_mut_back1 { s2 with part }
    ok (cont (iter1, v2))

/-- [seed_engine::program::parts::{seed_engine::program::Program}::cut_round]: loop 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.program.parts.Program.cut_round_loop
  (iter : core.ops.range.Range Std.Usize) (d : Std.Usize)
  (v : alloc.vec.Vec program.Step) (r : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (count : Std.Usize)
  (picked : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec program.Step)
  := do
  loop
    (fun (iter1, v1) => program.parts.Program.cut_round_loop.body d r all count
      picked iter1 v1)
    (iter, v)

/-- [seed_engine::program::parts::{seed_engine::program::Program}::cut_round]:
    Source: 'seed-engine/src/program/parts.rs' -/
def _root_.seed_engine.program.parts.Program.cut_round
  (self : program.Program) (r : Std.Usize) : Result program.Program := do
  let all ← program.members self.plan.parties.preparers
  let i := alloc.vec.Vec.len all
  let count ← i / self.plan.terms.f
  let (bytes, picked) ← program.parts.Program.picked self r count
  let s := alloc.vec.Vec.deref bytes
  let i1 ← program.parts.lightest s
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) bytes
      i1
  let used ←
    if i2 > 64#usize
    then ok (alloc.vec.Vec.len picked)
    else ok 0#usize
  let v ←
    program.parts.Program.cut_round_loop { start := 0#usize, «end» := used }
      self.plan.terms.f self.plan.steps r all count picked
  ok { self with plan := { self.plan with steps := v } }

/-- [seed_engine::program::parts::{seed_engine::program::Program}::cut_rounds]: loop body 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.parts.Program.cut_rounds_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some r =>
    let i ← r + 1#usize
    let self1 ← program.parts.Program.cut_round self i
    ok (cont (iter1, self1))

/-- [seed_engine::program::parts::{seed_engine::program::Program}::cut_rounds]: loop 0:
    Source: 'seed-engine/src/program/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.program.parts.Program.cut_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.parts.Program.cut_rounds_loop.body iter1
      self1)
    (iter, self)

/-- [seed_engine::program::parts::{seed_engine::program::Program}::cut_rounds]:
    Source: 'seed-engine/src/program/parts.rs' -/
def _root_.seed_engine.program.parts.Program.cut_rounds
  (self : program.Program) (weighed : Std.Usize) : Result program.Program := do
  let (b, rounds) ←
    if self.hides
    then ok (true, weighed)
    else ok (false, 0#usize)
  program.parts.Program.cut_rounds_loop { start := 0#usize, «end» := rounds }
    { self with hides := b }

/-- [seed_engine::program::runs::_]
    Source: 'seed-engine/src/program/runs.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.program.runs._ : Result Unit := massert (core.num.Usize.BITS = 64#u32)

/-- Trait implementation: [seed_engine::program::runs::{impl core::marker::StructuralPartialEq for seed_engine::program::runs::Checked}]
    Source: 'seed-engine/src/program/runs.rs' -/
@[reducible]
def _root_.seed_engine.program.runs.Checked.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.runs.Checked := {
}

/-- [seed_engine::program::runs::{impl core::cmp::PartialEq<seed_engine::program::runs::Checked> for seed_engine::program::runs::Checked}::eq]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Checked.Insts.CoreCmpPartialEqChecked.eq
  (self : program.runs.Checked) (other : program.runs.Checked) :
  Result Bool
  := do
  if self.rule = other.rule
  then
    if self.name = other.name
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq
          program.Folds.Insts.CoreCmpPartialEqFolds self.folds other.folds
      if b
      then
        if self.verdict = other.verdict
        then
          let b1 ←
            Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
              core.cmp.PartialEqUsize self.regions other.regions
          if b1
          then
            Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
              core.cmp.PartialEqUsize self.wires other.wires
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::program::runs::{impl core::cmp::PartialEq<seed_engine::program::runs::Checked> for seed_engine::program::runs::Checked}]
    Source: 'seed-engine/src/program/runs.rs' -/
@[reducible]
impl_def program.runs.Checked.Insts.CoreCmpPartialEqChecked :
  core.cmp.PartialEq program.runs.Checked program.runs.Checked := {
  eq := program.runs.Checked.Insts.CoreCmpPartialEqChecked.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.runs.Checked.Insts.CoreCmpPartialEqChecked
}

/-- [seed_engine::program::runs::{impl core::cmp::Eq for seed_engine::program::runs::Checked}::assert_fields_are_eq]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Checked.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.runs.Checked) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::program::runs::{impl core::cmp::Eq for seed_engine::program::runs::Checked}]
    Source: 'seed-engine/src/program/runs.rs' -/
@[reducible]
def _root_.seed_engine.program.runs.Checked.Insts.CoreCmpEq : core.cmp.Eq program.runs.Checked
  := {
  partialEqInst := program.runs.Checked.Insts.CoreCmpPartialEqChecked
  assert_fields_are_eq :=
    program.runs.Checked.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Alone}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Alone.Insts.CoreCloneClone.clone
  (self : program.Alone) : Result program.Alone := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.small
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.whole
  let w ← program.Wire.Insts.CoreCloneClone.clone self.mask
  let p ← program.Place.Insts.CoreCloneClone.clone self.opens
  let w1 ← program.Wire.Insts.CoreCloneClone.clone self.blinds
  let w2 ← program.Wire.Insts.CoreCloneClone.clone self.common
  ok
    {
      small := v,
      whole := v1,
      mask := w,
      opens := p,
      blinds := w1,
      common := w2
    }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Alone}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Alone.Insts.CoreCloneClone : core.clone.Clone program.Alone := {
  clone := program.Alone.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Folds}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Folds.Insts.CoreCloneClone.clone
  (self : program.Folds) : Result program.Folds := do
  let r ← program.Ring.Insts.CoreCloneClone.clone self.ring
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.small
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.whole
  let i ← lift (core.clone.impls.CloneUsize.clone self.weighed)
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.blocks
  let v3 ←
    alloc.vec.CloneVec.clone program.Place.Insts.CoreCloneClone self.levels
  let b ← lift (core.clone.impls.CloneBool.clone self.split)
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (BuiltinClone (program.Wire ×
      program.Place)) self.last
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.tested)
  let w ← program.Wire.Insts.CoreCloneClone.clone self.blinds
  let v4 ←
    alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone self.further
  let v5 ←
    alloc.vec.CloneVec.clone program.Alone.Insts.CoreCloneClone self.by_slot
  let b1 ← lift (core.clone.impls.CloneBool.clone self.alone)
  ok
    {
      ring := r,
      small := v,
      whole := v1,
      weighed := i,
      blocks := v2,
      levels := v3,
      split := b,
      last := o,
      tested := i1,
      blinds := w,
      further := v4,
      by_slot := v5,
      alone := b1
    }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Folds}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Folds.Insts.CoreCloneClone : core.clone.Clone program.Folds := {
  clone := program.Folds.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::runs::{impl core::clone::Clone for seed_engine::program::runs::Checked}::clone]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Checked.Insts.CoreCloneClone.clone
  (self : program.runs.Checked) : Result program.runs.Checked := do
  let v ←
    alloc.vec.CloneVec.clone program.Folds.Insts.CoreCloneClone self.folds
  ok { self with folds := v }

/-- Trait implementation: [seed_engine::program::runs::{impl core::clone::Clone for seed_engine::program::runs::Checked}]
    Source: 'seed-engine/src/program/runs.rs' -/
@[reducible]
def _root_.seed_engine.program.runs.Checked.Insts.CoreCloneClone : core.clone.Clone
  program.runs.Checked := {
  clone := program.runs.Checked.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::runs::{impl core::default::Default for seed_engine::program::runs::Growth}]
    Source: 'seed-engine/src/program/runs.rs' -/
@[reducible]
def _root_.seed_engine.program.runs.Growth.Insts.CoreDefaultDefault : core.default.Default
  program.runs.Growth := {
  default := program.runs.Growth.Insts.CoreDefaultDefault.default
}

/-- [seed_engine::program::runs::{seed_engine::program::runs::Due}::open]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Due.open (self : program.runs.Due) : Result Std.Usize := do
  let b ← alloc.vec.Vec.is_empty Global self.blocks
  if b
  then ok 0#usize
  else
    let i := alloc.vec.Vec.len self.blocks
    let i1 ← self.stands + i
    i1 + 1#usize

/-- [seed_engine::program::runs::{seed_engine::program::runs::Due}::counts]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Due.counts
  (self : program.runs.Due) («open» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  if self.single > 0#usize
  then
    let i ← «open» - 1#usize
    let i1 ← i - self.stands
    program.runs.least self.single i1
  else alloc.vec.CloneVec.clone core.clone.CloneUsize self.blocks

/-- [seed_engine::program::runs::tag_lines]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.tag_lines_loop.body
  (rule1 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (lines : Slice program.Line) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice program.Line))
    (Slice program.Line))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lines)
  | some i =>
    let l ← Slice.index_usize lines i
    let i1 ← rule.EARLY_ROWS
    let i2 ← lift (l.rule &&& i1)
    if i2 = 0#u64
    then
      let l1 ← Slice.index_usize lines i
      let i3 ← lift (l1.rule ||| rule1)
      let (l2, index_mut_back) ← Slice.index_mut_usize lines i
      let s := index_mut_back { l2 with rule := i3 }
      ok (cont (iter1, s))
    else ok (cont (iter1, lines))

/-- [seed_engine::program::runs::tag_lines]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.tag_lines_loop
  (iter : core.ops.range.Range Std.Usize) (lines : Slice program.Line)
  (rule1 : Std.U64) :
  Result (Slice program.Line)
  := do
  loop
    (fun (iter1, lines1) => program.runs.tag_lines_loop.body rule1 iter1
      lines1)
    (iter, lines)

/-- [seed_engine::program::runs::tag_lines]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.tag_lines
  (lines : Slice program.Line) («from» : Std.Usize) (rule1 : Std.U64) :
  Result (Slice program.Line)
  := do
  let i := Slice.len lines
  program.runs.tag_lines_loop { start := «from», «end» := i } lines rule1

/-- [seed_engine::program::runs::tag_places]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.tag_places_loop.body
  (rule1 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (ahead : Slice program.runs.Ahead) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    program.runs.Ahead)) (Slice program.runs.Ahead))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ahead)
  | some i =>
    let a ← Slice.index_usize ahead i
    let i1 ← lift (a.rule ||| rule1)
    let (a1, index_mut_back) ← Slice.index_mut_usize ahead i
    let s := index_mut_back { a1 with rule := i1 }
    ok (cont (iter1, s))

/-- [seed_engine::program::runs::tag_places]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.tag_places_loop
  (iter : core.ops.range.Range Std.Usize) (ahead : Slice program.runs.Ahead)
  (rule1 : Std.U64) :
  Result (Slice program.runs.Ahead)
  := do
  loop
    (fun (iter1, ahead1) => program.runs.tag_places_loop.body rule1 iter1
      ahead1)
    (iter, ahead)

/-- [seed_engine::program::runs::tag_places]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.tag_places
  (ahead : Slice program.runs.Ahead) («from» : Std.Usize) (rule1 : Std.U64) :
  Result (Slice program.runs.Ahead)
  := do
  let i := Slice.len ahead
  program.runs.tag_places_loop { start := «from», «end» := i } ahead rule1

/-- [seed_engine::program::runs::tag_checks]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.tag_checks_loop.body
  (rule1 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (checks : Slice program.runs.Checked) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    program.runs.Checked)) (Slice program.runs.Checked))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done checks)
  | some i =>
    let c ← Slice.index_usize checks i
    let i1 ← lift (c.rule ||| rule1)
    let (c1, index_mut_back) ← Slice.index_mut_usize checks i
    let s := index_mut_back { c1 with rule := i1 }
    ok (cont (iter1, s))

/-- [seed_engine::program::runs::tag_checks]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.tag_checks_loop
  (iter : core.ops.range.Range Std.Usize) (checks : Slice program.runs.Checked)
  (rule1 : Std.U64) :
  Result (Slice program.runs.Checked)
  := do
  loop
    (fun (iter1, checks1) => program.runs.tag_checks_loop.body rule1 iter1
      checks1)
    (iter, checks)

/-- [seed_engine::program::runs::tag_checks]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.tag_checks
  (checks : Slice program.runs.Checked) («from» : Std.Usize) (rule1 : Std.U64)
  :
  Result (Slice program.runs.Checked)
  := do
  let i := Slice.len checks
  program.runs.tag_checks_loop { start := «from», «end» := i } checks rule1

/-- [seed_engine::program::runs::open_and_linear]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.open_and_linear (step : program.Step) : Result Bool := do
  match step.kind with
  | program.Kind.Input _ => ok false
  | program.Kind.Note _ => ok false
  | program.Kind.Kept => ok false
  | program.Kind.Open =>
    match step.form with
    | none => ok false
    | some form =>
      match step.dot with
      | none => alloc.vec.Vec.is_empty Global form.products
      | some _ => ok false
  | program.Kind.Loose _ => ok false
  | program.Kind.Sum => ok false
  | program.Kind.Cut _ => ok false

/-- [seed_engine::program::runs::in_runs]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.in_runs (stream : program.Use) : Result program.Use := do
  let b ← program.Use.Insts.CoreCmpPartialEqUse.eq stream program.Use.Mask
  if b
  then ok program.Use.RunMask
  else ok program.Use.RunBlind

/-- [seed_engine::program::runs::kept_in]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.kept_in_loop.body
  (steps : Slice program.Step) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    let s ← Slice.index_usize steps i
    let b ← program.Kind.Insts.CoreCmpPartialEqKind.eq s.kind program.Kind.Kept
    let s1 ← Slice.index_usize steps i
    let (b1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) kept
        s1.round
    let kept1 := index_mut_back (b1 || b)
    ok (cont (iter1, kept1))

/-- [seed_engine::program::runs::kept_in]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.kept_in_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice program.Step)
  (kept : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, kept1) => program.runs.kept_in_loop.body steps iter1 kept1)
    (iter, kept)

/-- [seed_engine::program::runs::kept_in]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.kept_in
  (steps : Slice program.Step) (rounds : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  let i ← rounds + 1#usize
  let kept ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := Slice.len steps
  program.runs.kept_in_loop { start := 0#usize, «end» := i1 } steps kept

/-- [seed_engine::program::runs::file]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.file_loop.body
  (steps : Slice program.Step) (iter : core.ops.range.Range Std.Usize)
  (rounds : Slice (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.Usize))) (Slice (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rounds)
  | some i =>
    let s ← Slice.index_usize steps i
    let i1 ← s.round - 1#usize
    let (v, index_mut_back) ← Slice.index_mut_usize rounds i1
    let v1 ← alloc.vec.Vec.push v i
    let s1 := index_mut_back v1
    ok (cont (iter1, s1))

/-- [seed_engine::program::runs::file]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.file_loop
  (iter : core.ops.range.Range Std.Usize)
  (rounds : Slice (alloc.vec.Vec Std.Usize)) (steps : Slice program.Step) :
  Result (Slice (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, rounds1) => program.runs.file_loop.body steps iter1 rounds1)
    (iter, rounds)

/-- [seed_engine::program::runs::file]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.file
  (rounds : Slice (alloc.vec.Vec Std.Usize)) (steps : Slice program.Step)
  («from» : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len steps
  program.runs.file_loop { start := «from», «end» := i } rounds steps

/-- [seed_engine::program::runs::counted]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.counted_loop.body
  (rings : Slice program.runs.Due) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let d ← Slice.index_usize rings i
    let i1 := alloc.vec.Vec.len d.small
    let d1 ← Slice.index_usize rings i
    let i2 := alloc.vec.Vec.len d1.whole
    let i3 ← i1 + i2
    let out1 ← out + i3
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::counted]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.counted_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.runs.Due)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => program.runs.counted_loop.body rings iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::counted]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.counted
  (rings : Slice program.runs.Due) : Result Std.Usize := do
  let i := Slice.len rings
  program.runs.counted_loop { start := 0#usize, «end» := i } rings 0#usize

/-- [seed_engine::program::runs::{seed_engine::program::Program}::run]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.run
  (terms1 : keys.Terms) (online : Std.U32) (fixed : Bool) (folds : Bool) :
  Result program.Program
  := do
  let out ←
    program.Program.new terms1
      {
        preparers := online,
        outsiders := 0#u32,
        wide := online,
        narrow := online,
        folds
      }
  program.Program.need
    {
      out
        with
        plan := { out.plan with run := true },
        follows := true,
        packs := false,
        growth := { out.growth with fixed }
    } ((terms1.slots = 1#usize) || (¬ folds))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::name_line]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.name_line
  (self : program.Program) (i : Std.Usize) : Result program.Program := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      self.plan.lines i
  let b := core.option.Option.is_some l.wire
  let l1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      self.plan.lines i
  let b1 := core.option.Option.is_some l1.public
  let self1 ← program.Program.need self (b || b1)
  let (i1, _) := self1.name
  let (l2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Line) self1.plan.lines i
  let v ← alloc.vec.Vec.push self1.growth.covered false
  let v1 := index_mut_back { l2 with «name» := i1 }
  ok
    {
      self1
        with
        plan := { self1.plan with lines := v1 },
        growth := { self1.growth with covered := v }
    }

/-- [seed_engine::program::runs::{seed_engine::program::Program}::settle]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.settle_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← program.runs.Program.name_line self i
    ok (cont (iter1, self1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::settle]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.settle_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.runs.Program.settle_loop.body iter1 self1)
    (iter, self)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::settle]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.settle
  (self : program.Program) : Result program.Program := do
  let i := alloc.vec.Vec.len self.growth.covered
  let i1 := alloc.vec.Vec.len self.plan.lines
  program.runs.Program.settle_loop { start := i, «end» := i1 } self

/-- [seed_engine::program::runs::{seed_engine::program::Program}::named]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.named
  (self : program.Program) (name1 : Std.Usize) (position : Std.Usize) :
  Result program.Program
  := do
  let i ← 1#usize <<< 16#i32
  let self1 ← program.Program.need self (self.plan.run && (position < i))
  let self2 ← program.runs.Program.settle self1
  ok { self2 with «name» := (name1, position) }

/-- [seed_engine::program::runs::{seed_engine::program::Program}::tag]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.tag_loop.body
  (rule1 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.firm.Tallied) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.firm.Tallied)) (alloc.vec.Vec program.firm.Tallied))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.firm.Tallied) v i
    let i1 ← lift (t.rule ||| rule1)
    let v1 := index_mut_back { t with rule := i1 }
    ok (cont (iter1, v1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::tag]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.tag_loop
  (iter : core.ops.range.Range Std.Usize) (rule1 : Std.U64)
  (v : alloc.vec.Vec program.firm.Tallied) :
  Result (alloc.vec.Vec program.firm.Tallied)
  := do
  loop
    (fun (iter1, v1) => program.runs.Program.tag_loop.body rule1 iter1 v1)
    (iter, v)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::tag]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.tag
  (self : program.Program) (rule1 : Std.U64) : Result program.Program := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.plan.lines)
  let (i, i1, i2) := self.growth.tagged
  let s1 ← program.runs.tag_lines s i rule1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.growth.ahead)
  let s3 ← program.runs.tag_places s2 i2 rule1
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self.plan.checks)
  let s5 ← program.runs.tag_checks s4 i1 rule1
  let v := deref_mut_back s1
  let i3 := alloc.vec.Vec.len v
  let v1 := deref_mut_back2 s5
  let i4 := alloc.vec.Vec.len v1
  let v2 := deref_mut_back1 s3
  let i5 := alloc.vec.Vec.len v2
  match self.plan.firm with
  | none =>
    ok
      {
        self
          with
          plan := { self.plan with lines := v, checks := v1 },
          growth := { self.growth with ahead := v2, tagged := (i3, i4, i5) }
      }
  | some firm1 =>
    let i6 := alloc.vec.Vec.len firm1.tallies
    let v3 ←
      program.runs.Program.tag_loop
        { start := self.growth.tallies, «end» := i6 } rule1 firm1.tallies
    let i7 := alloc.vec.Vec.len v3
    ok
      {
        self
          with
          plan :=
            {
              self.plan
                with
                lines := v,
                checks := v1,
                firm := (some { firm1 with tallies := v3 })
            },
          growth :=
            {
              self.growth
                with
                ahead := v2, tagged := (i3, i4, i5), tallies := i7
            }
      }

/-- [seed_engine::program::runs::{seed_engine::program::Program}::before]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.before
  (self : program.Program) (w : program.Wire) (round : Std.Usize) :
  Result Bool
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let b ←
    program.Ring.Insts.CoreCmpPartialEqRing.eq node.ring program.Ring.Short
  ok ((b && (node.slot = self.slot)) && (node.ready < round))

/-- [seed_engine::program::{seed_engine::program::Program}::read]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.read
  (self : program.Program) (w : program.Wire) (ring : program.Ring)
  (slot : Std.Usize) (whole : Bool) :
  Result (Std.Usize × program.Program)
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq node.ring ring
  let self1 ←
    program.Program.need self (((b && (node.slot = slot)) && (¬ node.sealed))
      && whole)
  let self2 ← program.Program.here self1 w
  let i ← program.Program.ready self2 w
  ok (i, self2)

/-- [seed_engine::program::{seed_engine::program::Program}::read_if]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.read_if
  (self : program.Program) (linear : Option program.Wire) (ring : program.Ring)
  (slot : Std.Usize) (count : Std.Usize) :
  Result (Std.Usize × program.Program)
  := do
  match linear with
  | none => ok (0#usize, self)
  | some w =>
    let i ← program.Program.count self w
    program.Program.read self w ring slot (i = count)

/-- [seed_engine::program::MOST_DOT]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.program.MOST_DOT : Result Std.Usize := 1#usize <<< 20#i32

/-- [seed_engine::program::{seed_engine::program::Dot}::sized]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Dot.sized
  (self : program.Dot) (ring : program.Ring) : Result Bool := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  let most ← if b
             then ok 256#usize
             else ok 26#usize
  let i ← program.MOST_DOT
  let i1 ← program.MOST_DOT
  let i2 ← program.MOST_DOT
  ok ((((((((0#usize < self.outer) && (0#usize < self.rows)) && (0#usize <
    self.cols)) && (0#usize < self.inner)) && (self.outer <= i)) && (
    self.rows <= i1)) && (self.cols <= most)) && (self.inner <= i2))

/-- [seed_engine::program::{seed_engine::program::View}::near]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.View.near (self : program.View) : Result Bool := do
  let i ← program.MOST_DOT
  let most ← lift (UScalar.hcast .Isize i)
  let i1 ← -. most
  let i2 ← -. most
  let i3 ← -. most
  ok ((((((i1 <= self.start) && (i2 <= self.row)) && (i3 <= self.step)) &&
    (self.start <= most)) && (self.row <= most)) && (self.step <= most))

/-- [seed_engine::program::{seed_engine::program::Program}::dotted]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.dotted
  (self : program.Program) (dot : program.Dot) (linear : Option program.Wire) :
  Result ((program.Ring × Std.Usize × Std.Usize) × program.Program)
  := do
  let i := dot.left.wire
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let fits ← program.Dot.sized dot n.ring
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Bit
  let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Short
  let self1 ← program.Program.need self (fits && (b || b1))
  if fits
  then
    let i1 ← dot.rows * dot.cols
    let count ← i1 * dot.outer
    let i2 ← program.Program.count self1 dot.left.wire
    let b2 ← core.num.Usize.is_multiple_of i2 dot.outer
    let (first, self2) ←
      program.Program.read self1 dot.left.wire n.ring n1.slot b2
    let i3 ← program.Program.count self2 dot.right.wire
    let b3 ← core.num.Usize.is_multiple_of i3 dot.outer
    let (second, self3) ←
      program.Program.read self2 dot.right.wire n.ring n1.slot b3
    let (third, self4) ←
      program.Program.read_if self3 linear n.ring n1.slot count
    let b4 ← program.View.near dot.left
    let b5 ← program.View.near dot.right
    let self5 ← program.Program.need self4 (b4 && b5)
    let i4 ← program.larger first second
    let i5 ← program.larger i4 third
    ok ((n.ring, count, i5), self5)
  else ok ((n.ring, 1#usize, 0#usize), self1)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::early]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.early
  (self : program.Program) (left : program.View) (inner : program.Dot)
  (linear : program.Wire) (round : Std.Usize) :
  Result ((program.Early × program.Public) × program.Program)
  := do
  let (_, self1) ← program.Program.dotted self inner none
  let (_, self2) ←
    program.Program.dotted self1
      {
        left,
        right :=
          { wire := linear, start := 0#isize, row := 0#isize, step := 1#isize },
        outer := inner.cols,
        rows := 1#usize,
        cols := 1#usize,
        inner := inner.rows
      } (some linear)
  let b ← program.runs.Program.before self2 left.wire round
  let b1 ← program.runs.Program.before self2 linear round
  let self3 ← program.Program.need self2 (b && b1)
  let b2 ← program.runs.Program.before self3 inner.left.wire round
  let b3 ← program.runs.Program.before self3 inner.right.wire round
  let self4 ← program.Program.need self3 (b2 && b3)
  let self5 ←
    program.Program.need self4 ((self4.plan.run && (¬
      self4.plan.parties.folds)) && (inner.outer = 1#usize))
  let (place, self6) ←
    program.Program.step self5 round program.Kind.Open program.Ring.Short
      inner.cols self.plan.parties.preparers
  let («public», self7) ←
    program.Program.shown self6 program.Ring.Short inner.cols round false
  let (step, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self7.plan.steps place
  let f ← program.Form.impl.linear linear
  let (i, _) := self7.name
  let v ←
    alloc.vec.Vec.push self7.growth.ahead
      ({
         place,
         dot :=
           {
             left,
             right :=
               {
                 wire := linear,
                 start := 0#isize,
                 row := 0#isize,
                 step := 1#isize
               },
             outer := inner.cols,
             rows := 1#usize,
             cols := 1#usize,
             inner := inner.rows
           },
         inner,
         linear,
         «name» := i,
         kept := false,
         rule := 0#u64
       } : program.runs.Ahead)
  let i1 := alloc.vec.Vec.len v
  let i2 ← i1 - 1#usize
  let v1 :=
    index_mut_back
      {
        step
          with
          form := (some f),
          «public» := (some «public»),
          slot := self7.slot,
          dot :=
            (some
              {
                left,
                right :=
                  {
                    wire := linear,
                    start := 0#isize,
                    row := 0#isize,
                    step := 1#isize
                  },
                outer := inner.cols,
                rows := 1#usize,
                cols := 1#usize,
                inner := inner.rows
              }),
          inner := (some inner)
      }
  ok ((i2, «public»),
    {
      self7
        with
        plan := { self7.plan with steps := v1 },
        growth := { self7.growth with ahead := v }
    })

/-- [seed_engine::program::{seed_engine::program::Step}::less]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Step.less
  (self : program.Step) :
  Result ((Option program.Wire) × (Option program.Public))
  := do
  let b := core.option.Option.is_some self.out
  if b
  then ok (self.out, none)
  else ok (none, self.public)

/-- [seed_engine::program::{seed_engine::program::Program}::dot_line]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.dot_line
  (self : program.Program) («at» : Std.Usize) (dot : program.Dot)
  (linear : Option program.Wire) (rule1 : Std.U64) :
  Result program.Program
  := do
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self.plan.steps «at»
  let v := index_mut_back { s with dot := (some dot) }
  let (slot, self1) ←
    program.Program.send { self with plan := { self.plan with steps := v } }
      «at»
      {
        products := (alloc.vec.Vec.new (program.Wire × program.Wire)),
        linear,
        star := none
      }
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self1.plan.steps «at»
  let p ← program.Step.less step
  let line ←
    program.Line.plain (step.ring, step.count)
      {
        products := (alloc.vec.Vec.new (program.Wire × program.Wire)),
        linear,
        star := none
      } p slot rule1
  let (i, _) := self1.name
  let v1 ←
    alloc.vec.Vec.push self1.plan.lines
      { line with dot := (some dot), «name» := i }
  ok { self1 with plan := { self1.plan with lines := v1 } }

/-- [seed_engine::program::{seed_engine::program::Program}::keep_dot]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.keep_dot
  (self : program.Program) (dot : program.Dot) (panel : Std.U32)
  (after : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let ((ring, count, ready), self1) ← program.Program.dotted self dot none
  let self2 ← program.Program.panel self1 panel true
  let i ← program.larger ready after
  let i1 ← i + 1#usize
  let («at», self3) ←
    program.Program.step self2 i1 program.Kind.Kept ring count panel
  let (out, self4) ← program.Program.masked self3 «at» program.Family.All 0#u32
  let self5 ← program.Program.dot_line self4 «at» dot none rule.KEPT_ROWS
  ok (out, self5)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::late]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.late
  (self : program.Program) (early : program.Early) (after : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Ahead) self.growth.ahead early
  let form ← program.Form.impl.linear a.linear
  let (i, _) := self.name
  let i1 ← rule.EARLY_ROWS
  let rule1 ← lift (i1 ||| a.rule)
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps a.place
  let self1 ← program.Program.need self ((¬ a.kept) && (a.name = i))
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.runs.Ahead) self1.growth.ahead early
  let b := core.option.Option.is_some self1.plan.firm
  let i2 ← lift (UScalar.cast_fromBool .Usize b)
  let round ← lift (core.num.Usize.saturating_sub step.round i2)
  let v := index_mut_back { a1 with kept := true }
  let i3 ← program.larger after round
  let (kept, self2) ←
    program.Program.keep_dot
      {
        self1
          with
          slot := step.slot, growth := { self1.growth with ahead := v }
      } a.inner self1.plan.parties.preparers i3
  let line ←
    program.Line.plain (program.Ring.Short, a.dot.outer) form (none,
      step.public) (some step.slot) rule1
  let v1 ←
    alloc.vec.Vec.push self2.plan.lines
      {
        line
          with
          dot :=
            (some { a.dot with right := { a.dot.right with wire := kept } })
      }
  ok (kept,
    { self2 with plan := { self2.plan with lines := v1 }, slot := self.slot })

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_slots]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.line_slots_loop.body
  (self : program.Program) (v : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let i ← 1#u32 <<< n.slot
    let out1 ← lift (out ||| i)
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_slots]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.line_slots_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (v : alloc.vec.Vec program.Wire) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.runs.Program.line_slots_loop.body self v
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::line_slots]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.line_slots
  (self : program.Program) (line : program.Line) : Result Std.U32 := do
  let i ← lift (core.option.Option.unwrap_or line.slot 0#usize)
  let out ← 1#u32 <<< i
  let i1 := alloc.vec.Vec.len line.parts
  program.runs.Program.line_slots_loop { start := 0#usize, «end» := i1 } self
    line.parts out

/-- [seed_engine::program::runs::{seed_engine::program::Program}::slots_of]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.slots_of_loop.body
  (self : program.Program) (lines : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize lines i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i1
    let i2 ← program.runs.Program.line_slots self l
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::slots_of]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.slots_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (lines : Slice Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => program.runs.Program.slots_of_loop.body self lines
      iter1 out1)
    (iter, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::slots_of]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.slots_of
  (self : program.Program) (lines : Slice Std.Usize) : Result Std.U32 := do
  let i := Slice.len lines
  program.runs.Program.slots_of_loop { start := 0#usize, «end» := i } self
    lines 0#u32

/-- [seed_engine::program::runs::{seed_engine::program::Program}::cover]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.cover_loop.body
  (lines : alloc.vec.Vec program.Line) (p : (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (covered : alloc.vec.Vec Bool)
  (among : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Std.Usize)) ((Std.Usize × Std.Usize) × (alloc.vec.Vec
    Bool) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, covered, among))
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) covered
        i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        lines i
    let (i1, _) := p
    if (¬ b) && (l.name = i1)
    then
      let among1 ← alloc.vec.Vec.push among i
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          covered i
      let covered1 := index_mut_back true
      ok (cont (iter1, covered1, among1))
    else ok (cont (iter1, covered, among))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::cover]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.cover_loop
  (iter : core.ops.range.Range Std.Usize) (lines : alloc.vec.Vec program.Line)
  (p : (Std.Usize × Std.Usize)) (covered : alloc.vec.Vec Bool)
  (among : alloc.vec.Vec Std.Usize) :
  Result ((Std.Usize × Std.Usize) × (alloc.vec.Vec Bool) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, covered1, among1) => program.runs.Program.cover_loop.body
      lines p iter1 covered1 among1)
    (iter, covered, among)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::cover]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.cover
  (self : program.Program) :
  Result ((alloc.vec.Vec Std.Usize) × program.Program)
  := do
  let i := alloc.vec.Vec.len self.plan.lines
  let (p, covered, among) ←
    program.runs.Program.cover_loop { start := 0#usize, «end» := i }
      self.plan.lines self.name self.growth.covered (alloc.vec.Vec.new
      Std.Usize)
  ok (among, { self with «name» := p, growth := { self.growth with covered } })

/-- [seed_engine::program::runs::{seed_engine::program::Program}::due]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.due
  (self : program.Program) (among : Slice Std.Usize) (i : Std.Usize)
  (after : Std.Usize) :
  Result program.runs.Due
  := do
  let (small1, _, _) ← Array.index_usize program.runs.RINGS i
  let (_, ring, _) ← Array.index_usize program.runs.RINGS i
  let (_, _, pack) ← Array.index_usize program.runs.RINGS i
  let (small2, whole, groups, single) ←
    program.Program.sorted self among small1 ring pack
  let (blocks, split) ←
    program.Program.eights self ring pack (groups, single) 0#usize
  let s := alloc.vec.Vec.deref small2
  let i1 ← program.runs.Program.stands self s
  let s1 := alloc.vec.Vec.deref whole
  let i2 ← program.runs.Program.stands self s1
  let i3 ← program.larger i1 i2
  let stands ← program.larger after i3
  let b ← alloc.vec.Vec.is_empty Global blocks
  if (groups = 0#usize) && (¬ b)
  then
    let v ← program.runs.least single 0#usize
    ok { ring, small := small2, whole, blocks := v, split, single, stands }
  else
    ok
      { ring, small := small2, whole, blocks, split, single := 0#usize, stands
      }

/-- [seed_engine::program::runs::{seed_engine::program::Program}::rings_due]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.rings_due_loop.body
  (self : program.Program) (among : Slice Std.Usize) (after : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rings : alloc.vec.Vec program.runs.Due) («open» : Std.Usize)
  (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.runs.Due) × Std.Usize × Std.Usize) ((alloc.vec.Vec
    program.runs.Due) × Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rings, «open», last))
  | some i =>
    let due ← program.runs.Program.due self among i after
    let i1 ← program.runs.Due.open due
    let open1 ← program.larger «open» i1
    let i2 := alloc.vec.Vec.len due.small
    let i3 := alloc.vec.Vec.len due.whole
    let i4 ← i2 + i3
    if i4 > 0#usize
    then
      let last1 ← program.larger last due.stands
      let rings1 ← alloc.vec.Vec.push rings due
      ok (cont (iter1, rings1, open1, last1))
    else ok (cont (iter1, rings, open1, last))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::rings_due]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.rings_due_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (among : Slice Std.Usize) (after : Std.Usize)
  (rings : alloc.vec.Vec program.runs.Due) («open» : Std.Usize)
  (last : Std.Usize) :
  Result ((alloc.vec.Vec program.runs.Due) × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, rings1, open1, last1) =>
      program.runs.Program.rings_due_loop.body self among after iter1 rings1
      open1 last1)
    (iter, rings, «open», last)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::rings_due]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.rings_due
  (self : program.Program) (among : Slice Std.Usize) (after : Std.Usize) :
  Result ((alloc.vec.Vec program.runs.Due) × Std.Usize × Std.Usize)
  := do
  let (rings, «open», last) ←
    program.runs.Program.rings_due_loop { start := 0#usize, «end» := 3#usize }
      self among after (alloc.vec.Vec.new program.runs.Due) 0#usize 0#usize
  let i ← program.larger last «open»
  let i1 ← i + 1#usize
  ok (rings, «open», i1)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::openers]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.openers_loop.body
  (t : keys.Terms) (g : program.runs.Growth) (panel : Std.U32) :
  Result (ControlFlow Std.U32 Std.U32)
  := do
  let i ← rule.OPEN_FROM_ALL
  let b ← rule.off g.without i
  if b
  then
    let i1 ← core.num.U32.count_ones panel
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← t.f + 1#usize
    if i2 > i3
    then
      let i4 ← lift (core.num.U32.leading_zeros panel)
      let i5 ← 31#u32 - i4
      let i6 ← 1#u32 <<< i5
      let panel1 ← lift (panel ^^^ i6)
      ok (cont panel1)
    else ok (done panel)
  else ok (done panel)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::openers]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.openers_loop
  (t : keys.Terms) (g : program.runs.Growth) (panel : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun panel1 => program.runs.Program.openers_loop.body t g panel1)
    panel

/-- [seed_engine::program::runs::{seed_engine::program::Program}::openers]:
    Source: 'seed-engine/src/program/runs.rs' -/
@[reducible]
def _root_.seed_engine.program.runs.Program.openers
  (self : program.Program) : Result Std.U32 := do
  program.runs.Program.openers_loop self.plan.terms self.growth
    self.plan.parties.preparers

/-- [seed_engine::program::runs::{seed_engine::program::Program}::level]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.level
  (self : program.Program) (ring : program.Ring) (blocks : Std.Usize)
  (round : Std.Usize) :
  Result (program.Place × program.Program)
  := do
  let i ← 2#usize * blocks
  let i1 ← i - 2#usize
  let («at», self1) ←
    program.Program.step self round program.Kind.Kept ring i1
      self.plan.parties.preparers
  let (_, self2) ← program.Program.masked self1 «at» program.Family.All 0#u32
  ok («at», self2)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::levels]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.levels_loop.body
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
    let i ← Slice.index_usize blocks l
    let i1 ← weighed + 1#usize
    let i2 ← i1 + l
    let (p, self1) ← program.runs.Program.level self ring i i2
    let out1 ← alloc.vec.Vec.push out p
    ok (cont (iter1, self1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::levels]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.levels_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (blocks : Slice Std.Usize) (weighed : Std.Usize)
  (out : alloc.vec.Vec program.Place) :
  Result ((alloc.vec.Vec program.Place) × program.Program)
  := do
  loop
    (fun (iter1, self1, out1) => program.runs.Program.levels_loop.body ring
      blocks weighed iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::levels]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.levels
  (self : program.Program) (ring : program.Ring) (blocks : Slice Std.Usize)
  (weighed : Std.Usize) :
  Result ((alloc.vec.Vec program.Place) × program.Program)
  := do
  let i := Slice.len blocks
  program.runs.Program.levels_loop { start := 0#usize, «end» := i } self ring
    blocks weighed (alloc.vec.Vec.new program.Place)

/-- [seed_engine::program::{seed_engine::program::Program}::drawn]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.drawn
  (self : program.Program) (stream : program.Use) (family1 : program.Family)
  (ring : program.Ring) (count : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let (v, self1) ←
    program.Program.drawn_in self stream family1 ring count 0#u32
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire) v
      0#usize
  ok (w, self1)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::last]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.last
  (self : program.Program) (ring : program.Ring) (levels : Std.Usize)
  («open» : Std.Usize) :
  Result ((Option (program.Wire × program.Place)) × program.Program)
  := do
  if levels = 0#usize
  then ok (none, self)
  else
    let (mask, self1) ←
      program.Program.drawn self program.Use.Mask program.Family.All ring
        1#usize
    let i ← program.runs.Program.openers self1
    let («at», self2) ←
      program.Program.step self1 «open» program.Kind.Open ring 1#usize i
    let (p, self3) ← program.Program.shown self2 ring 1#usize «open» false
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Step) self3.plan.steps «at»
    let v := index_mut_back { s with «public» := (some p) }
    ok (some (mask, «at»),
      { self3 with plan := { self3.plan with steps := v } })

/-- [seed_engine::program::runs::{seed_engine::program::Program}::copy_if]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.copy_if
  (self : program.Program) (used : Bool) (blinds : program.Wire)
  (slot : Std.Usize) (first : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes blinds
  let count ← program.Program.count self blinds
  if used
  then
    program.Program.apart self program.Use.Blind n.ring count slot (some first)
  else ok (blinds, self)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::copies]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.copies_loop.body
  (blinds : program.Wire) (used : Std.U32) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some slot =>
    let i ← used >>> slot
    let i1 ← lift (i &&& 1#u32)
    let (w, self1) ←
      program.runs.Program.copy_if self (i1 = 1#u32) blinds slot first
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, self1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::copies]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.copies_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (blinds : program.Wire) (used : Std.U32) (first : Std.Usize)
  (out : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  loop
    (fun (iter1, self1, out1) => program.runs.Program.copies_loop.body blinds
      used first iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::copies]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.copies
  (self : program.Program) (blinds : program.Wire) (used : Std.U32) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  let i := alloc.vec.Vec.len self.plan.regions
  let first ← i - 1#usize
  program.runs.Program.copies_loop
    { start := 1#usize, «end» := self.plan.terms.slots } self blinds used first
    (alloc.vec.Vec.new program.Wire)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::folds]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.folds
  (self : program.Program) (due : program.runs.Due) («open» : Std.Usize)
  (verdict : Std.Usize) :
  Result (program.Folds × program.Program)
  := do
  let blocks ← program.runs.Due.counts due «open»
  let b ← alloc.vec.Vec.is_empty Global blocks
  let weighed ←
    if b
    then verdict - 1#usize
    else do
         let i ← «open» - 1#usize
         let i1 := alloc.vec.Vec.len blocks
         i - i1
  let s := alloc.vec.Vec.deref blocks
  let (levels, self1) ← program.runs.Program.levels self due.ring s weighed
  let i := alloc.vec.Vec.len blocks
  let (last, self2) ← program.runs.Program.last self1 due.ring i «open»
  let b1 := core.option.Option.is_some last
  let i1 ← lift (UScalar.cast_fromBool .Usize b1)
  let tested ← 1#usize + i1
  let i2 ← tested * self2.plan.terms.n
  let (blinds, self3) ←
    program.Program.apart self2 program.Use.Blind due.ring i2 0#usize none
  let s1 := alloc.vec.Vec.deref due.small
  let i3 ← program.runs.Program.slots_of self3 s1
  let (further, self4) ← program.runs.Program.copies self3 blinds i3
  let small1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize due.small
  let whole ← alloc.vec.CloneVec.clone core.clone.CloneUsize due.whole
  ok
    ({
       ring := due.ring,
       small := small1,
       whole,
       weighed,
       blocks,
       levels,
       split := due.split,
       last,
       tested,
       blinds,
       further,
       by_slot := (alloc.vec.Vec.new program.Alone),
       alone := false
     }, self4)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::all_folds]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.all_folds_loop.body
  (rings : Slice program.runs.Due) («open» : Std.Usize) (verdict : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : alloc.vec.Vec program.Folds) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Folds)) ((alloc.vec.Vec program.Folds) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let d ← Slice.index_usize rings i
    let (f, self1) ← program.runs.Program.folds self d «open» verdict
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, self1, out1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::all_folds]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.all_folds_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (rings : Slice program.runs.Due) («open» : Std.Usize) (verdict : Std.Usize)
  (out : alloc.vec.Vec program.Folds) :
  Result ((alloc.vec.Vec program.Folds) × program.Program)
  := do
  loop
    (fun (iter1, self1, out1) => program.runs.Program.all_folds_loop.body rings
      «open» verdict iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::all_folds]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.all_folds
  (self : program.Program) (rings : Slice program.runs.Due)
  («open» : Std.Usize) (verdict : Std.Usize) :
  Result ((alloc.vec.Vec program.Folds) × program.Program)
  := do
  let i := Slice.len rings
  program.runs.Program.all_folds_loop { start := 0#usize, «end» := i } self
    rings «open» verdict (alloc.vec.Vec.new program.Folds)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::check]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.check
  (self : program.Program) (after : Std.Usize) :
  Result (program.Check × program.Program)
  := do
  let self1 ← program.runs.Program.settle self
  let (among, self2) ← program.runs.Program.cover self1
  let s := alloc.vec.Vec.deref among
  let (rings, «open», verdict) ← program.runs.Program.rings_due self2 s after
  let b ← alloc.vec.Vec.is_empty Global among
  let o ← program.runs.Plan.verdict_in self2.plan verdict
  let b1 := core.option.Option.is_none o
  let self3 ← program.Program.need self2 ((self2.plan.run && (¬ b)) && b1)
  let s1 := alloc.vec.Vec.deref rings
  let i ← program.runs.counted s1
  let i1 := alloc.vec.Vec.len among
  let self4 ← program.Program.need self3 (i = i1)
  let regions := alloc.vec.Vec.len self4.plan.regions
  let wires := alloc.vec.Vec.len self4.plan.nodes
  let s2 := alloc.vec.Vec.deref rings
  let (folds, self5) ←
    program.runs.Program.all_folds { self4 with slot := 0#usize } s2 «open»
      verdict
  let i2 := alloc.vec.Vec.len self5.plan.regions
  let i3 := alloc.vec.Vec.len self5.plan.nodes
  let (name1, _) := self5.name
  let rule1 ← rule.CHECKS
  let v ←
    alloc.vec.Vec.push self5.plan.checks
      ({
         «name» := name1,
         folds,
         verdict,
         regions := (regions, i2),
         wires := (wires, i3),
         rule := rule1
       } : program.runs.Checked)
  let i4 := alloc.vec.Vec.len v
  let i5 ← i4 - 1#usize
  ok (i5,
    { self5 with plan := { self5.plan with checks := v }, slot := self2.slot })

/-- [seed_engine::program::runs::{seed_engine::program::Program}::verdict]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.verdict
  (self : program.Program) (check1 : program.Check) : Result Std.Usize := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self.plan.checks check1
  ok c.verdict

/-- [seed_engine::program::runs::{seed_engine::program::Program}::after_verdict]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.after_verdict
  (self : program.Program) (round : Std.Usize) (kept : Slice Bool) :
  Result Bool
  := do
  let i ← round - 1#usize
  let b ← Slice.index_usize kept i
  let i1 ← round - 1#usize
  let o ← program.runs.Plan.verdict_in self.plan i1
  let b1 := core.option.Option.is_some o
  ok ((¬ b) && b1)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::sent_by]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.sent_by
  (self : program.Program) (round : Std.Usize) (all : Bool) (linear : Bool)
  (kept : Slice Bool) :
  Result Bool
  := do
  if round = 1#usize
  then ok (linear && (all || self.growth.fixed))
  else
    if all
    then ok true
    else
      if linear
      then program.runs.Program.after_verdict self round kept
      else ok false

/-- [seed_engine::program::runs::{seed_engine::program::Program}::admits]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.admits
  (self : program.Program) (step : program.Step) (kept : Slice Bool) :
  Result Bool
  := do
  let b ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Kept
  let b1 ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Open
  let b2 ← alloc.vec.Vec.is_empty Global step.also
  let b3 := core.option.Option.is_none step.packed
  let b4 ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Kept
  let b5 := core.option.Option.is_none step.form
  let i ← rule.OPEN_FROM_ALL
  let b6 ← rule.off self.growth.without i
  let b7 ← program.runs.open_and_linear step
  let b8 ←
    program.runs.Program.sent_by self step.round ((step.senders =
      self.plan.parties.preparers) && (b3 || b4)) b7 kept
  ok (((b || b1) && b2) && (b8 || (b5 && b6)))

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Use> for seed_engine::program::Use}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Use.Insts.CoreCmpPartialEqUse : core.cmp.PartialEq program.Use
  program.Use := {
  eq := program.Use.Insts.CoreCmpPartialEqUse.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Use.Insts.CoreCmpPartialEqUse
}

/-- [seed_engine::program::runs::{seed_engine::program::Program}::place_region]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.place_region
  (self : program.Program) (i : Std.Usize) : Result program.Program := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Region)
      self.plan.regions i
  let b ←
    core.cmp.PartialEq.ne.trait_default program.Use.Insts.CoreCmpPartialEqUse
      r.stream program.Use.Source
  let b1 ←
    program.Family.Insts.CoreCmpPartialEqFamily.eq r.family program.Family.All
  let self1 ← program.Program.need self ((b && b1) && (r.also = 0#u32))
  let stream ← program.runs.in_runs r.stream
  let s := alloc.vec.Vec.deref self1.plan.regions
  let start ← program.runs.first_block s i stream
  let (r1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Region) self1.plan.regions i
  let v := index_mut_back { r1 with stream, apart := true, start }
  ok { self1 with plan := { self1.plan with regions := v } }

/-- [seed_engine::program::runs::{seed_engine::program::Program}::place]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.place_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← program.runs.Program.place_region self i
    ok (cont (iter1, self1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::place]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.place_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.runs.Program.place_loop.body iter1 self1)
    (iter, self)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::place]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.place
  (self : program.Program) : Result program.Program := do
  let i := alloc.vec.Vec.len self.plan.regions
  program.runs.Program.place_loop { start := self.growth.regions, «end» := i }
    self

/-- [seed_engine::program::runs::{seed_engine::program::Program}::takes_all]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.takes_all_loop.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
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
    let b ← program.runs.taken n
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    ok (cont (iter1, good && (b && (n1.ready < 256#usize))))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::takes_all]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.takes_all_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.Program.takes_all_loop.body v iter1
      good1)
    (iter, good)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::takes_all]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.takes_all (self : program.Program) : Result Bool := do
  let i := alloc.vec.Vec.len self.plan.nodes
  program.runs.Program.takes_all_loop
    { start := self.growth.nodes, «end» := i } self.plan.nodes true

/-- [seed_engine::program::runs::{seed_engine::program::Program}::last_round]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.last_round_loop0.body
  (v : alloc.vec.Vec program.runs.Checked)
  (iter : core.ops.range.Range Std.Usize) (rounds : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rounds)
  | some i =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.runs.Checked) v i
    let rounds1 ← program.larger rounds c.verdict
    ok (cont (iter1, rounds1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::last_round]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.last_round_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.runs.Checked) (rounds : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, rounds1) => program.runs.Program.last_round_loop0.body v iter1
      rounds1)
    (iter, rounds)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::last_round]: loop body 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.last_round_loop1.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (rounds : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rounds)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let rounds1 ← program.larger rounds s.round
    ok (cont (iter1, rounds1))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::last_round]: loop 1:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.last_round_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (rounds : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, rounds1) => program.runs.Program.last_round_loop1.body v iter1
      rounds1)
    (iter, rounds)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::last_round]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.last_round
  (self : program.Program) : Result Std.Usize := do
  let rounds := alloc.vec.Vec.len self.plan.rounds
  let i := alloc.vec.Vec.len self.plan.checks
  let rounds1 ←
    program.runs.Program.last_round_loop0 { start := 0#usize, «end» := i }
      self.plan.checks rounds
  let i1 := alloc.vec.Vec.len self.plan.steps
  let rounds2 ←
    program.runs.Program.last_round_loop1
      { start := self.growth.steps, «end» := i1 } self.plan.steps rounds1
  let i2 ← program.firm.Plan.last_reveal self.plan
  program.larger rounds2 i2

/-- [seed_engine::program::runs::{seed_engine::program::Program}::admits_all]: loop body 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.runs.Program.admits_all_loop.body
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
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (kept : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done good)
  | some i4 =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v1 i4
    let s1 := alloc.vec.Vec.deref kept
    let b6 ←
      program.runs.Program.admits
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
        } s s1
    ok (cont (iter1, good && b6))

/-- [seed_engine::program::runs::{seed_engine::program::Program}::admits_all]: loop 0:
    Source: 'seed-engine/src/program/runs.rs' -/
@[rust_loop]
def _root_.seed_engine.program.runs.Program.admits_all_loop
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
  (kept : alloc.vec.Vec Bool) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.runs.Program.admits_all_loop.body t p v v1
      v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 i3 b2 b3 p1 g o3 b4 b5
      kept iter1 good1)
    (iter, good)

/-- [seed_engine::program::runs::{seed_engine::program::Program}::admits_all]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.admits_all
  (self : program.Program) (rounds : Std.Usize) : Result Bool := do
  let b := core.option.Option.is_some self.plan.firm
  if b
  then program.firm.Program.admits_firm_run self
  else
    let s := alloc.vec.Vec.deref self.plan.steps
    let kept ← program.runs.kept_in s rounds
    let i := alloc.vec.Vec.len self.plan.steps
    program.runs.Program.admits_all_loop { start := 0#usize, «end» := i }
      self.plan.terms self.plan.parties self.plan.nodes self.plan.steps
      self.plan.publics self.plan.lines self.plan.regions self.plan.ties
      self.plan.numbers self.plan.factors self.plan.factors_ready
      self.plan.own_wires self.plan.link self.plan.weighed self.plan.folds
      self.plan.run self.plan.checks self.plan.covered self.plan.rounds
      self.plan.firm self.plan.seals self.slot self.follows self.packs
      self.name self.growth self.wide self.hides self.refused kept true

/-- [seed_engine::program::{seed_engine::program::Program}::later]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.later_loop0.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (later : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done later)
  | some i =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b : Bool ←
      match node.ring with
      | program.Ring.Bit => ok false
      | program.Ring.Residue => ok false
      | program.Ring.K => ok false
      | program.Ring.F => ok false
      | program.Ring.Z _ => ok false
      | program.Ring.L _ => ok false
      | program.Ring.P => ok false
      | program.Ring.Six => ok false
      | program.Ring.Short => ok true
      | program.Ring.P26 => ok true
      | program.Ring.Large => ok false
      | program.Ring.Large6 => ok false
    let b1 : Bool ←
      match node.op with
      | program.Op.Drawn _ _ => ok false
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
      | program.Op.Pick _ _ => ok true
      | program.Op.Zero => ok true
    ok (cont (iter1, (later || b) || b1))

/-- [seed_engine::program::{seed_engine::program::Program}::later]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.later_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (later : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, later1) => program.Program.later_loop0.body v iter1 later1)
    (iter, later)

/-- [seed_engine::program::{seed_engine::program::Program}::later]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.later_loop1.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (later : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done later)
  | some i =>
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let b := core.option.Option.is_some step.dot
    let b1 ← alloc.vec.Vec.is_empty Global step.parts
    let b2 ← alloc.vec.Vec.is_empty Global step.also
    ok (cont (iter1, later || ((b || (¬ b1)) || (¬ b2))))

/-- [seed_engine::program::{seed_engine::program::Program}::later]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.later_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (later : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, later1) => program.Program.later_loop1.body v iter1 later1)
    (iter, later)

/-- [seed_engine::program::{seed_engine::program::Program}::later]: loop body 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.later_loop2.body
  (v : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (iter : core.ops.range.Range Std.Usize) (later : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done later)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v i
    let i1 := alloc.vec.Vec.len v1
    ok (cont (iter1, later || (i1 > 1#usize)))

/-- [seed_engine::program::{seed_engine::program::Program}::later]: loop 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.later_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (later : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, later1) => program.Program.later_loop2.body v iter1 later1)
    (iter, later)

/-- [seed_engine::program::{seed_engine::program::Program}::later]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.later (self : program.Program) : Result Bool := do
  let i := alloc.vec.Vec.len self.plan.nodes
  let later ←
    program.Program.later_loop0 { start := 0#usize, «end» := i }
      self.plan.nodes (self.plan.run || self.follows)
  let i1 := alloc.vec.Vec.len self.plan.steps
  let later1 ←
    program.Program.later_loop1 { start := 0#usize, «end» := i1 }
      self.plan.steps later
  let i2 := alloc.vec.Vec.len self.plan.ties
  let later2 ←
    program.Program.later_loop2 { start := 0#usize, «end» := i2 }
      self.plan.ties later1
  let (_, b) ← program.Plan.linked self.plan program.Ring.F
  ok (later2 || b)

/-- [seed_engine::program::{seed_engine::program::Program}::unmixed]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.unmixed_loop.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (rings : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rings)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b : Bool ←
      match n.ring with
      | program.Ring.Bit => ok false
      | program.Ring.Residue => ok false
      | program.Ring.K => ok false
      | program.Ring.F => ok false
      | program.Ring.Z _ => ok true
      | program.Ring.L _ => ok true
      | program.Ring.P => ok true
      | program.Ring.Six => ok true
      | program.Ring.Short => ok false
      | program.Ring.P26 => ok false
      | program.Ring.Large => ok true
      | program.Ring.Large6 => ok true
    ok (cont (iter1, rings || b))

/-- [seed_engine::program::{seed_engine::program::Program}::unmixed]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.unmixed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (rings : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, rings1) => program.Program.unmixed_loop.body v iter1 rings1)
    (iter, rings)

/-- [seed_engine::program::{seed_engine::program::Program}::unmixed]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.unmixed
  (self : program.Program) : Result program.Program := do
  let later ← program.Program.later self
  let i := alloc.vec.Vec.len self.plan.nodes
  let rings ←
    program.Program.unmixed_loop { start := 0#usize, «end» := i }
      self.plan.nodes false
  let (self1, rings1) ←
    if rings
    then do
         let (b, self2) ← program.firm.Program.widens self
         ok (self2, ¬ b)
    else ok (self, false)
  if rings1
  then program.Program.need self1 (¬ later)
  else program.Program.need self1 (¬ false)

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Dealer}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Dealer.Insts.CoreCloneClone.clone
  (self : program.Dealer) : Result program.Dealer := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.owner)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.numbers
  let v1 ← alloc.vec.CloneVec.clone program.Sums.Insts.CoreCloneClone self.sums
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.depth)
  let p ← program.Place.Insts.CoreCloneClone.clone self.list
  let w ← program.Wire.Insts.CoreCloneClone.clone self.left
  let w1 ← program.Wire.Insts.CoreCloneClone.clone self.right
  let w2 ← program.Wire.Insts.CoreCloneClone.clone self.claims
  let w3 ← program.Wire.Insts.CoreCloneClone.clone self.last
  ok
    {
      owner := i,
      numbers := v,
      sums := v1,
      depth := i1,
      list := p,
      left := w,
      right := w1,
      claims := w2,
      last := w3
    }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Dealer}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Dealer.Insts.CoreCloneClone : core.clone.Clone program.Dealer := {
  clone := program.Dealer.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Link}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Link.Insts.CoreCloneClone.clone
  (self : program.Link) : Result program.Link := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.after)
  let a ←
    core.array.CloneArray.clone program.Place.Insts.CoreCloneClone self.coins
  let v ←
    alloc.vec.CloneVec.clone program.Dealer.Insts.CoreCloneClone self.dealers
  ok { after := i, coins := a, dealers := v }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Link}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Link.Insts.CoreCloneClone : core.clone.Clone program.Link := {
  clone := program.Link.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Numbers}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Numbers.Insts.CoreCloneClone.clone
  (self : program.Numbers) : Result program.Numbers := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.owner)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.count)
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (program.Wire × Std.U32)) self.bits
  let f ← program.Factors.Insts.CoreCloneClone.clone self.factors
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.modulus)
  ok { owner := i, count := i1, bits := v, factors := f, modulus := i2 }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Numbers}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Numbers.Insts.CoreCloneClone : core.clone.Clone program.Numbers
  := {
  clone := program.Numbers.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Line}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Line.Insts.CoreCloneClone : core.clone.Clone program.Line := {
  clone := program.Line.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Shown}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Shown.Insts.CoreCloneClone.clone
  (self : program.Shown) : Result program.Shown := do
  let r ← program.Ring.Insts.CoreCloneClone.clone self.ring
  let i ← lift (core.clone.impls.CloneUsize.clone self.count)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.ready)
  let b ← lift (core.clone.impls.CloneBool.clone self.given)
  ok { ring := r, count := i, ready := i1, given := b }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Shown}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Shown.Insts.CoreCloneClone : core.clone.Clone program.Shown := {
  clone := program.Shown.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Step}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Step.Insts.CoreCloneClone.clone
  (self : program.Step) : Result program.Step := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.round)
  let k1 ← program.Kind.Insts.CoreCloneClone.clone self.kind
  let r ← program.Ring.Insts.CoreCloneClone.clone self.ring
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.count)
  let i2 ← lift (core.clone.impls.CloneU32.clone self.senders)
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Form.Insts.CoreCloneClone self.form
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Wire.Insts.CoreCloneClone self.mask
  let o2 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Wire.Insts.CoreCloneClone self.out
  let o3 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Public.Insts.CoreCloneClone self.public
  let o4 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Public.Insts.CoreCloneClone self.voids
  let o5 ←
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneUsize
      self.packed
  let b ← lift (core.clone.impls.CloneBool.clone self.read)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.slot)
  let o6 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Dot.Insts.CoreCloneClone self.dot
  let o7 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Dot.Insts.CoreCloneClone self.inner
  let v ← alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone self.parts
  let v1 ←
    alloc.vec.CloneVec.clone (BuiltinClone (program.Wire × program.Wire))
      self.also
  let i4 ← lift (core.clone.impls.CloneU32.clone self.unseen)
  let i5 ← lift (core.clone.impls.CloneUsize.clone self.part)
  ok
    {
      round := i,
      kind := k1,
      ring := r,
      count := i1,
      senders := i2,
      form := o,
      mask := o1,
      out := o2,
      «public» := o3,
      voids := o4,
      packed := o5,
      read := b,
      slot := i3,
      dot := o6,
      inner := o7,
      parts := v,
      also := v1,
      unseen := i4,
      part := i5
    }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Step}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Step.Insts.CoreCloneClone : core.clone.Clone program.Step := {
  clone := program.Step.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Picks}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Picks.Insts.CoreCloneClone.clone
  (self : program.Picks) : Result program.Picks := do
  ok self

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Op}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Op.Insts.CoreCloneClone.clone
  (self : program.Op) : Result program.Op := do
  match self with
  | program.Op.Drawn __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneUsize.clone __self_1)
    ok (program.Op.Drawn i i1)
  | program.Op.Second __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneUsize.clone __self_1)
    ok (program.Op.Second i i1)
  | program.Op.Low __self_0 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    ok (program.Op.Low w)
  | program.Op.Sum __self_0 __self_1 =>
    let v ← alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone __self_0
    let b ← lift (core.clone.impls.CloneBool.clone __self_1)
    ok (program.Op.Sum v b)
  | program.Op.Given => ok program.Op.Given
  | program.Op.OfSet __self_0 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    ok (program.Op.OfSet i)
  | program.Op.Shown => ok program.Op.Shown
  | program.Op.Xor __self_0 __self_1 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    let w1 ← program.Wire.Insts.CoreCloneClone.clone __self_1
    ok (program.Op.Xor w w1)
  | program.Op.Not __self_0 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    ok (program.Op.Not w)
  | program.Op.And __self_0 __self_1 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    let p ← program.Public.Insts.CoreCloneClone.clone __self_1
    ok (program.Op.And w p)
  | program.Op.Flip __self_0 __self_1 =>
    let w ← program.Wire.Insts.CoreCloneClone.clone __self_0
    let p ← program.Public.Insts.CoreCloneClone.clone __self_1
    ok (program.Op.Flip w p)
  | program.Op.Concat __self_0 =>
    let v ←
      alloc.vec.CloneVec.clone (BuiltinClone (program.Wire × Std.Usize ×
        Std.Usize)) __self_0
    ok (program.Op.Concat v)
  | program.Op.Pick __self_0 __self_1 =>
    let v ← alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone __self_0
    let p ← program.Picks.Insts.CoreCloneClone.clone __self_1
    ok (program.Op.Pick v p)
  | program.Op.Zero => ok program.Op.Zero

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Node}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Node.Insts.CoreCloneClone.clone
  (self : program.Node) : Result program.Node := do
  let r ← program.Ring.Insts.CoreCloneClone.clone self.ring
  let i ← lift (core.clone.impls.CloneUsize.clone self.count)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.ready)
  let i2 ← lift (core.clone.impls.CloneU32.clone self.known)
  let b ← lift (core.clone.impls.CloneBool.clone self.output)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.slot)
  let b1 ← lift (core.clone.impls.CloneBool.clone self.sealed)
  let o ← program.Op.Insts.CoreCloneClone.clone self.op
  ok
    {
      ring := r,
      count := i,
      ready := i1,
      known := i2,
      output := b,
      slot := i3,
      sealed := b1,
      op := o
    }

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Node}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Node.Insts.CoreCloneClone : core.clone.Clone program.Node := {
  clone := program.Node.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Region}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Region.Insts.CoreCloneClone.clone
  (self : program.Region) : Result program.Region := do
  ok self

/-- Trait implementation: [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Region}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Region.Insts.CoreCloneClone : core.clone.Clone program.Region := {
  clone := program.Region.Insts.CoreCloneClone.clone
}

/-- [seed_engine::program::{impl core::clone::Clone for seed_engine::program::Plan}::clone]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.Insts.CoreCloneClone.clone
  (self : program.Plan) : Result program.Plan := do
  let t ← keys.Terms.Insts.CoreCloneClone.clone self.terms
  let p ← program.Parties.Insts.CoreCloneClone.clone self.parties
  let v ← alloc.vec.CloneVec.clone program.Node.Insts.CoreCloneClone self.nodes
  let v1 ←
    alloc.vec.CloneVec.clone program.Step.Insts.CoreCloneClone self.steps
  let v2 ←
    alloc.vec.CloneVec.clone program.Shown.Insts.CoreCloneClone self.publics
  let v3 ←
    alloc.vec.CloneVec.clone program.Line.Insts.CoreCloneClone self.lines
  let v4 ←
    alloc.vec.CloneVec.clone program.Region.Insts.CoreCloneClone self.regions
  let v5 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      program.Wire.Insts.CoreCloneClone) self.ties
  let v6 ←
    alloc.vec.CloneVec.clone program.Numbers.Insts.CoreCloneClone self.numbers
  let v7 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.factors
  let i ← lift (core.clone.impls.CloneUsize.clone self.factors_ready)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.own_wires)
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.Link.Insts.CoreCloneClone self.link
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.weighed)
  let v8 ←
    alloc.vec.CloneVec.clone program.Folds.Insts.CoreCloneClone self.folds
  let b ← lift (core.clone.impls.CloneBool.clone self.run)
  let v9 ←
    alloc.vec.CloneVec.clone program.runs.Checked.Insts.CoreCloneClone
      self.checks
  let b1 ← lift (core.clone.impls.CloneBool.clone self.covered)
  let v10 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      core.clone.CloneUsize) self.rounds
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.firm.Firm.Insts.CoreCloneClone self.firm
  let o2 ←
    core.option.Option.Insts.CoreCloneClone.clone
      program.sealed.Seals.Insts.CoreCloneClone self.seals
  ok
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
    }

/-- [seed_engine::program::runs::{seed_engine::program::Program}::grow]:
    Source: 'seed-engine/src/program/runs.rs' -/
def _root_.seed_engine.program.runs.Program.grow
  (self : program.Program) :
  Result ((core.result.Result program.Plan Abort) × program.Program)
  := do
  let self1 ← program.runs.Program.settle self
  let self2 ← program.runs.Program.place self1
  let self3 ← program.Program.unmixed self2
  let rounds ← program.runs.Program.last_round self3
  let b ← alloc.vec.Vec.is_empty Global self3.plan.ties
  let b1 ← alloc.vec.Vec.is_empty Global self3.plan.numbers
  let self4 ← program.Program.need self3 ((self3.plan.run && b) && b1)
  let self5 ← program.Program.need self4 (rounds < 256#usize)
  if self5.refused
  then ok (core.result.Result.Err Abort.Order, self5)
  else
    let b2 ← program.runs.Program.takes_all self5
    let b3 ← program.runs.Program.admits_all self5 rounds
    let self6 ← program.Program.need self5 (b2 && b3)
    if self6.refused
    then ok (core.result.Result.Err Abort.Order, self6)
    else
      let v ←
        alloc.vec.Vec.resize (core.clone.CloneallocvecVec
          core.clone.CloneUsize) self6.plan.rounds rounds (alloc.vec.Vec.new
          Std.Usize)
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
      let s1 := alloc.vec.Vec.deref self6.plan.steps
      let s2 ← program.runs.file s s1 self6.growth.steps
      let i := alloc.vec.Vec.len self6.plan.steps
      let i1 := alloc.vec.Vec.len self6.plan.nodes
      let i2 := alloc.vec.Vec.len self6.plan.regions
      let v1 := deref_mut_back s2
      let p ←
        program.Plan.Insts.CoreCloneClone.clone
          { self6.plan with rounds := v1 }
      ok (core.result.Result.Ok p,
        {
          self6
            with
            plan := { self6.plan with rounds := v1 },
            growth :=
              { self6.growth with steps := i, nodes := i1, regions := i2 }
        })

/-- [seed_engine::program::spread::{seed_engine::program::Program}::most_in_slots]: loop body 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.spread.Program.most_in_slots_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (all : Slice Std.Usize) (small1 : program.Ring) (ring : program.Ring)
  (pack : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (groups : Std.Usize) (single : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (groups, single))
  | some s =>
    let v11 ←
      program.spread.Program.in_slot
        {
          plan :=
            {
              terms :=
                { n := i, f := i1, holders := a, long := l, slots := i2 },
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i3,
              own_wires := i4,
              link := o,
              weighed := i5,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          slot := i6,
          follows := b2,
          packs := b3,
          «name» := p1,
          growth := g,
          wide := o3,
          hides := b4,
          refused := b5
        } all s
    let s1 := alloc.vec.Vec.deref v11
    let (_, _, i7, i8) ←
      program.Program.sorted
        {
          plan :=
            {
              terms :=
                { n := i, f := i1, holders := a, long := l, slots := i2 },
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i3,
              own_wires := i4,
              link := o,
              weighed := i5,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          slot := i6,
          follows := b2,
          packs := b3,
          «name» := p1,
          growth := g,
          wide := o3,
          hides := b4,
          refused := b5
        } s1 small1 ring pack
    let groups1 ← program.larger groups i7
    let single1 ← program.larger single i8
    ok (cont (iter1, groups1, single1))

/-- [seed_engine::program::spread::{seed_engine::program::Program}::most_in_slots]: loop 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.program.spread.Program.most_in_slots_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (all : Slice Std.Usize) (small1 : program.Ring) (ring : program.Ring)
  (pack : Std.Usize) (groups : Std.Usize) (single : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, groups1, single1) =>
      program.spread.Program.most_in_slots_loop.body i i1 a l i2 p v v1 v2 v3
      v4 v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 i6 b2 b3 p1 g o3 b4 b5 all
      small1 ring pack iter1 groups1 single1)
    (iter, groups, single)

/-- [seed_engine::program::spread::{seed_engine::program::Program}::most_in_slots]:
    Source: 'seed-engine/src/program/spread.rs' -/
def _root_.seed_engine.program.spread.Program.most_in_slots
  (self : program.Program) (all : Slice Std.Usize)
  (p : (program.Ring × program.Ring)) (pack : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let (small1, ring) := p
  program.spread.Program.most_in_slots_loop
    { start := 0#usize, «end» := self.plan.terms.slots } self.plan.terms.n
    self.plan.terms.f self.plan.terms.holders self.plan.terms.long
    self.plan.terms.slots self.plan.parties self.plan.nodes self.plan.steps
    self.plan.publics self.plan.lines self.plan.regions self.plan.ties
    self.plan.numbers self.plan.factors self.plan.factors_ready
    self.plan.own_wires self.plan.link self.plan.weighed self.plan.folds
    self.plan.run self.plan.checks self.plan.covered self.plan.rounds
    self.plan.firm self.plan.seals self.slot self.follows self.packs 
    self.name self.growth self.wide self.hides self.refused all small1 ring
    pack 0#usize 0#usize

/-- [seed_engine::program::spread::{seed_engine::program::Program}::fit_slots]:
    Source: 'seed-engine/src/program/spread.rs' -/
def _root_.seed_engine.program.spread.Program.fit_slots
  (self : program.Program) : Result program.Program := do
  let b := core.option.Option.is_none self.plan.firm
  let b1 ← alloc.vec.Vec.is_empty Global self.plan.ties
  let self1 ←
    program.Program.need self ((¬ (((self.plan.terms.slots > 1#usize) &&
      self.plan.parties.folds) && b)) || (b1 && (¬ self.follows)))
  program.Program.need self1 (¬ (self1.hides && self1.follows))

/-- [seed_engine::program::spread::{seed_engine::program::Program}::slots_with]: loop body 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.spread.Program.slots_with_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (small1 : Slice Std.Usize) (whole : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done out)
  | some s =>
    let v11 ←
      program.spread.Program.in_slot
        {
          plan :=
            {
              terms :=
                { n := i, f := i1, holders := a, long := l, slots := i2 },
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i3,
              own_wires := i4,
              link := o,
              weighed := i5,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          slot := i6,
          follows := b2,
          packs := b3,
          «name» := p1,
          growth := g,
          wide := o3,
          hides := b4,
          refused := b5
        } small1 s
    let i7 := alloc.vec.Vec.len v11
    let v12 ←
      program.spread.Program.in_slot
        {
          plan :=
            {
              terms :=
                { n := i, f := i1, holders := a, long := l, slots := i2 },
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i3,
              own_wires := i4,
              link := o,
              weighed := i5,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          slot := i6,
          follows := b2,
          packs := b3,
          «name» := p1,
          growth := g,
          wide := o3,
          hides := b4,
          refused := b5
        } whole s
    let i8 := alloc.vec.Vec.len v12
    let i9 ← i7 + i8
    if (s = 0#usize) || (i9 > 0#usize)
    then let out1 ← alloc.vec.Vec.push out s
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::program::spread::{seed_engine::program::Program}::slots_with]: loop 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.program.spread.Program.slots_with_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (small1 : Slice Std.Usize) (whole : Slice Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.spread.Program.slots_with_loop.body i i1 a l
      i2 p v v1 v2 v3 v4 v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 i6 b2 b3 p1 g
      o3 b4 b5 small1 whole iter1 out1)
    (iter, out)

/-- [seed_engine::program::spread::{seed_engine::program::Program}::slots_with]:
    Source: 'seed-engine/src/program/spread.rs' -/
@[reducible]
def _root_.seed_engine.program.spread.Program.slots_with
  (self : program.Program) (small1 : Slice Std.Usize) (whole : Slice Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  program.spread.Program.slots_with_loop
    { start := 0#usize, «end» := self.plan.terms.slots } self.plan.terms.n
    self.plan.terms.f self.plan.terms.holders self.plan.terms.long
    self.plan.terms.slots self.plan.parties self.plan.nodes self.plan.steps
    self.plan.publics self.plan.lines self.plan.regions self.plan.ties
    self.plan.numbers self.plan.factors self.plan.factors_ready
    self.plan.own_wires self.plan.link self.plan.weighed self.plan.folds
    self.plan.run self.plan.checks self.plan.covered self.plan.rounds
    self.plan.firm self.plan.seals self.slot self.follows self.packs 
    self.name self.growth self.wide self.hides self.refused small1 whole
    (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::program::spread::{seed_engine::program::Program}::alone]:
    Source: 'seed-engine/src/program/spread.rs' -/
def _root_.seed_engine.program.spread.Program.alone
  (self : program.Program) (ring : program.Ring)
  (p : ((Slice Std.Usize) × (Slice Std.Usize))) (s : Std.Usize)
  («open» : Std.Usize) :
  Result (program.Alone × program.Program)
  := do
  let (small1, whole) := p
  let small2 ← program.spread.Program.in_slot self small1 s
  let whole1 ← program.spread.Program.in_slot self whole s
  let (mask, self1) ←
    program.Program.apart self program.Use.Mask ring 1#usize s none
  let («at», self2) ←
    program.Program.step self1 «open» program.Kind.Open ring 1#usize
      self1.plan.parties.narrow
  let (p1, self3) ← program.Program.shown self2 ring 1#usize «open» false
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self3.plan.steps «at»
  let v := index_mut_back { s1 with «public» := (some p1) }
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) v «at»
  let v1 := index_mut_back1 { s2 with slot := s }
  ok
    ({
       small := small2,
       whole := whole1,
       mask,
       opens := «at»,
       blinds := mask,
       common := mask
     }, { self3 with plan := { self3.plan with steps := v1 } })

/-- [seed_engine::program::spread::spreads]:
    Source: 'seed-engine/src/program/spread.rs' -/
def _root_.seed_engine.program.spread.spreads (ring : program.Ring) : Result Bool := do
  match ring with
  | program.Ring.Bit => ok false
  | program.Ring.Residue => ok false
  | program.Ring.K => ok true
  | program.Ring.F => ok true
  | program.Ring.Z _ => ok false
  | program.Ring.L _ => ok true
  | program.Ring.P => ok false
  | program.Ring.Six => ok false
  | program.Ring.Short => ok false
  | program.Ring.P26 => ok false
  | program.Ring.Large => ok false
  | program.Ring.Large6 => ok false

/-- [seed_engine::program::spread::{seed_engine::program::Program}::spread]: loop body 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.spread.Program.spread_loop0.body
  (ring : program.Ring) («open» : Std.Usize) (small1 : alloc.vec.Vec Std.Usize)
  (whole : alloc.vec.Vec Std.Usize) (slots : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (by_slot : alloc.vec.Vec program.Alone) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Alone)) (program.Program × (alloc.vec.Vec
    program.Alone)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, by_slot))
  | some i =>
    let s := alloc.vec.Vec.deref small1
    let s1 := alloc.vec.Vec.deref whole
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        slots i
    let (a, self1) ← program.spread.Program.alone self ring (s, s1) i1 «open»
    let by_slot1 ← alloc.vec.Vec.push by_slot a
    ok (cont (iter1, self1, by_slot1))

/-- [seed_engine::program::spread::{seed_engine::program::Program}::spread]: loop 0:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.program.spread.Program.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) («open» : Std.Usize) (small1 : alloc.vec.Vec Std.Usize)
  (whole : alloc.vec.Vec Std.Usize) (by_slot : alloc.vec.Vec program.Alone)
  (slots : alloc.vec.Vec Std.Usize) :
  Result (program.Program × (alloc.vec.Vec program.Alone))
  := do
  loop
    (fun (iter1, self1, by_slot1) => program.spread.Program.spread_loop0.body
      ring «open» small1 whole slots iter1 self1 by_slot1)
    (iter, self, by_slot)

/-- [seed_engine::program::spread::{seed_engine::program::Program}::spread]: loop body 1:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.spread.Program.spread_loop1.body
  (ring : program.Ring) (targets : Std.Usize) (slots : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (by_slot : alloc.vec.Vec program.Alone) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Alone)) (program.Program × (alloc.vec.Vec
    program.Alone)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, by_slot))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        slots i
    let (w, self1) ←
      program.Program.apart self program.Use.Blind ring targets i1 none
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Alone) by_slot i
    let by_slot1 := index_mut_back { a with blinds := w }
    ok (cont (iter1, self1, by_slot1))

/-- [seed_engine::program::spread::{seed_engine::program::Program}::spread]: loop 1:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.program.spread.Program.spread_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (targets : Std.Usize)
  (by_slot : alloc.vec.Vec program.Alone) (slots : alloc.vec.Vec Std.Usize) :
  Result (program.Program × (alloc.vec.Vec program.Alone))
  := do
  loop
    (fun (iter1, self1, by_slot1) => program.spread.Program.spread_loop1.body
      ring targets slots iter1 self1 by_slot1)
    (iter, self, by_slot)

/-- [seed_engine::program::spread::{seed_engine::program::Program}::spread]: loop body 2:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.spread.Program.spread_loop2.body
  (ring : program.Ring) (targets : Std.Usize) (slots : alloc.vec.Vec Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (by_slot : alloc.vec.Vec program.Alone) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Alone)) (program.Program × (alloc.vec.Vec
    program.Alone)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, by_slot))
  | some i =>
    let copy ← if i > 0#usize
               then ok (some first)
               else ok none
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        slots i
    let (w, self1) ←
      program.Program.apart self program.Use.Blind ring targets i1 copy
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Alone) by_slot i
    let by_slot1 := index_mut_back { a with common := w }
    ok (cont (iter1, self1, by_slot1))

/-- [seed_engine::program::spread::{seed_engine::program::Program}::spread]: loop 2:
    Source: 'seed-engine/src/program/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.program.spread.Program.spread_loop2
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (targets : Std.Usize)
  (by_slot : alloc.vec.Vec program.Alone) (slots : alloc.vec.Vec Std.Usize)
  (first : Std.Usize) :
  Result (program.Program × (alloc.vec.Vec program.Alone))
  := do
  loop
    (fun (iter1, self1, by_slot1) => program.spread.Program.spread_loop2.body
      ring targets slots first iter1 self1 by_slot1)
    (iter, self, by_slot)

/-- [seed_engine::program::spread::{seed_engine::program::Program}::spread]:
    Source: 'seed-engine/src/program/spread.rs' -/
def _root_.seed_engine.program.spread.Program.spread
  (self : program.Program) (ring : program.Ring)
  (t : ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
  Std.Usize) × Bool)) (levels : alloc.vec.Vec program.Place)
  (p : (Std.Usize × Std.Usize)) (targets : Std.Usize) :
  Result program.Program
  := do
  let (small1, whole, blocks, split) := t
  let (weighed, «open») := p
  let b ← program.spread.spreads ring
  let self1 ← program.Program.need self b
  let s := alloc.vec.Vec.deref small1
  let s1 := alloc.vec.Vec.deref whole
  let slots ← program.spread.Program.slots_with self1 s s1
  let i := alloc.vec.Vec.len slots
  let (self2, by_slot) ←
    program.spread.Program.spread_loop0 { start := 0#usize, «end» := i } self1
      ring «open» small1 whole (alloc.vec.Vec.new program.Alone) slots
  let i1 := alloc.vec.Vec.len by_slot
  let (self3, by_slot1) ←
    program.spread.Program.spread_loop1 { start := 0#usize, «end» := i1 } self2
      ring targets by_slot slots
  let first := alloc.vec.Vec.len self3.plan.regions
  let i2 := alloc.vec.Vec.len by_slot1
  let (self4, by_slot2) ←
    program.spread.Program.spread_loop2 { start := 0#usize, «end» := i2 } self3
      ring targets by_slot1 slots first
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Alone)
      by_slot2 0#usize
  let v ←
    alloc.vec.Vec.push self4.plan.folds
      ({
         ring,
         small := small1,
         whole,
         weighed,
         blocks,
         levels,
         split,
         last := none,
         tested := 1#usize,
         blinds := a.blinds,
         further := (alloc.vec.Vec.new program.Wire),
         by_slot := by_slot2,
         alone := false
       } : program.Folds)
  ok { self4 with plan := { self4.plan with folds := v } }

/-- [seed_engine::program::{seed_engine::program::Form}::squares]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Form.squares (self : program.Form) : Result Bool := do
  let i := alloc.vec.Vec.len self.products
  let one : Bool ←
    if i = 1#usize
    then ok (core.option.Option.is_none self.star)
    else ok false
  if one
  then
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) self.products 0#usize
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) self.products 0#usize
    let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq w w1
    if b
    then
      let (w2, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (program.Wire × program.Wire)) self.products 0#usize
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        program.Wire.Insts.CoreCmpPartialEqWire self.linear (some w2)
    else ok false
  else ok false

/-- [seed_engine::program::{seed_engine::program::Form}::reads]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Form.reads_loop.body
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (marked : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let b ← Slice.index_usize marked w
    let b1 : Bool ←
      if b
      then ok true
      else
        do
        let (_, w1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (program.Wire × program.Wire)) v i
        Slice.index_usize marked w1
    ok (cont (iter1, out || b1))

/-- [seed_engine::program::{seed_engine::program::Form}::reads]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Form.reads_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (marked : Slice Bool)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => program.Form.reads_loop.body v marked iter1 out1)
    (iter, out)

/-- [seed_engine::program::{seed_engine::program::Form}::reads]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Form.reads
  (self : program.Form) (marked : Slice Bool) : Result Bool := do
  let i := alloc.vec.Vec.len self.products
  let out ←
    program.Form.reads_loop { start := 0#usize, «end» := i } self.products
      marked false
  let out1 ←
    match self.linear with
    | none => ok out
    | some a => do
                let b ← Slice.index_usize marked a
                ok (out || b)
  match self.star with
  | none => ok out1
  | some p =>
    let (x, s) := p
    let b ← Slice.index_usize marked x
    let b1 ← if b
             then ok true
             else Slice.index_usize marked s
    ok (out1 || b1)

/-- [seed_engine::program::size]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.size
  (lines : ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
  (alloc.vec.Vec Std.Usize) × Bool)) :
  Result Std.Usize
  := do
  let (v, v1, _, _) := lines
  let i := alloc.vec.Vec.len v
  let i1 := alloc.vec.Vec.len v1
  i + i1

/-- [seed_engine::program::{seed_engine::program::Program}::turn_to]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.turn_to
  (self : program.Program) (slot : Std.Usize) : Result program.Program := do
  let self1 ← program.Program.need self (slot < self.plan.terms.slots)
  ok { self1 with slot }

/-- [seed_engine::program::{seed_engine::program::Program}::follow]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.follow
  (self : program.Program) : Result program.Program := do
  ok { self with follows := true }

/-- [seed_engine::program::{seed_engine::program::Program}::check_ring]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.check_ring
  (self : program.Program) (bits : Std.Usize) : Result program.Program := do
  let ri ← core.ops.range.RangeInclusive.new 1#usize 41#usize
  let b ←
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri bits
  let self1 ← program.Program.need self b
  ok { self1 with wide := (some bits) }

/-- [seed_engine::program::{seed_engine::program::Program}::pack]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.pack
  (self : program.Program) (on : Bool) : Result program.Program := do
  ok { self with packs := on }

/-- [seed_engine::program::{seed_engine::program::Program}::paired]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.paired
  (self : program.Program) (count : Std.Usize) :
  Result ((program.Wire × program.Wire) × program.Program)
  := do
  let (first, self1) ←
    program.Program.apart self program.Use.Source program.Ring.Residue count
      0#usize none
  if self1.slot = 0#usize
  then ok ((first, first), self1)
  else
    let i := alloc.vec.Vec.len self1.plan.regions
    let i1 ← i - 1#usize
    let (w, self2) ←
      program.Program.apart self1 program.Use.Source program.Ring.Residue count
        self1.slot (some i1)
    ok ((first, w), self2)

/-- [seed_engine::program::{seed_engine::program::Program}::output]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.output
  (self : program.Program) (w : program.Wire) : Result program.Program := do
  let (n, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Node) self.plan.nodes w
  let v := index_mut_back { n with output := true }
  ok { self with plan := { self.plan with nodes := v } }

/-- [seed_engine::program::{seed_engine::program::Program}::source]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.source
  (self : program.Program) (family1 : program.Family) (ring : program.Ring)
  (count : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.checks ring
  let self1 ← program.Program.need self (¬ b)
  program.Program.drawn self1 program.Use.Source family1 ring count

/-- [seed_engine::program::{seed_engine::program::Program}::second]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.second
  (self : program.Program) (first : program.Wire) (ring : program.Ring) :
  Result (program.Wire × program.Program)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes first
  match n.op with
  | program.Op.Drawn region «at» =>
    let i ← program.Program.count self first
    program.Program.node self ring i 0#usize 0#u32 (program.Op.Second region
      «at»)
  | program.Op.Second _ _ => ok (first, self)
  | program.Op.Low _ => ok (first, self)
  | program.Op.Sum _ _ => ok (first, self)
  | program.Op.Given => ok (first, self)
  | program.Op.OfSet _ => ok (first, self)
  | program.Op.Shown => ok (first, self)
  | program.Op.Xor _ _ => ok (first, self)
  | program.Op.Not _ => ok (first, self)
  | program.Op.And _ _ => ok (first, self)
  | program.Op.Flip _ _ => ok (first, self)
  | program.Op.Concat _ => ok (first, self)
  | program.Op.Pick _ _ => ok (first, self)
  | program.Op.Zero => ok (first, self)

/-- [seed_engine::program::{seed_engine::program::Program}::source_up]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.source_up
  (self : program.Program) (count : Std.Usize) :
  Result ((program.Wire × program.Wire) × program.Program)
  := do
  let ((v, _), self1) ←
    program.Program.drawn_as self program.Use.Source program.Family.All
      (program.Ring.Z 17#usize, count) (program.Unit.Up, count) (self.slot,
      0#u32)
  let first ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire) v
      0#usize
  let (up, self2) ← program.Program.second self1 first program.Ring.P
  let (n, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Node) self2.plan.nodes up
  let v1 := index_mut_back { n with sealed := true }
  ok ((first, up), { self2 with plan := { self2.plan with nodes := v1 } })

/-- [seed_engine::program::{seed_engine::program::Program}::source_down]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.source_down
  (self : program.Program) (count : Std.Usize) :
  Result ((program.Wire × program.Wire) × program.Program)
  := do
  let ((v, _), self1) ←
    program.Program.drawn_as self program.Use.Source program.Family.All
      (program.Ring.P, count) (program.Unit.Down, count) (self.slot, 0#u32)
  let first ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire) v
      0#usize
  let (n, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Node) self1.plan.nodes first
  let v1 := index_mut_back { n with sealed := true }
  let (w, self2) ←
    program.Program.second
      { self1 with plan := { self1.plan with nodes := v1 } } first
      (program.Ring.Z 41#usize)
  ok ((first, w), self2)

/-- [seed_engine::program::{seed_engine::program::Program}::everywhere]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.everywhere_loop.body
  (stream : program.Use) (ring : program.Ring) (count : Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some slot =>
    if slot > 0#usize
    then
      let (w, self1) ←
        program.Program.apart self stream ring count slot (some first)
      let out1 ← alloc.vec.Vec.push out w
      ok (cont (iter1, self1, out1))
    else
      let (w, self1) ← program.Program.apart self stream ring count slot none
      let out1 ← alloc.vec.Vec.push out w
      ok (cont (iter1, self1, out1))

/-- [seed_engine::program::{seed_engine::program::Program}::everywhere]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.everywhere_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (stream : program.Use) (ring : program.Ring) (count : Std.Usize)
  (first : Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  loop
    (fun (iter1, self1, out1) => program.Program.everywhere_loop.body stream
      ring count first iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::program::{seed_engine::program::Program}::everywhere]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.everywhere
  (self : program.Program) (stream : program.Use) (ring : program.Ring)
  (count : Std.Usize) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  let first := alloc.vec.Vec.len self.plan.regions
  program.Program.everywhere_loop
    { start := 0#usize, «end» := self.plan.terms.slots } self stream ring count
    first (alloc.vec.Vec.new program.Wire)

/-- [seed_engine::program::{seed_engine::program::Program}::source_small]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.source_small_loop.body
  (first : Std.Usize) (all : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let i ← first + s
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Region) self.plan.regions i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        all s
    let (n, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Node) self.plan.nodes w
    let v := index_mut_back1 { n with sealed := true }
    let v1 := index_mut_back { r with unit := program.Unit.Small }
    ok (cont (iter1,
      { self with plan := { self.plan with nodes := v, regions := v1 } }))

/-- [seed_engine::program::{seed_engine::program::Program}::source_small]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.source_small_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (first : Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.source_small_loop.body first all
      iter1 self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::source_small]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.source_small
  (self : program.Program) (count : Std.Usize) :
  Result ((program.Wire × program.Wire × (alloc.vec.Vec program.Wire)) ×
    program.Program)
  := do
  let first := alloc.vec.Vec.len self.plan.regions
  let (all, self1) ←
    program.Program.everywhere self program.Use.Source (program.Ring.Z
      17#usize) count
  let i := alloc.vec.Vec.len all
  let self2 ←
    program.Program.source_small_loop { start := 0#usize, «end» := i } self1
      first all
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      all 0#usize
  let (w1, self3) ← program.Program.second self2 w program.Ring.P
  let w2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      all 0#usize
  let (w3, self4) ← program.Program.second self3 w2 program.Ring.Residue
  ok ((w1, w3, all), self4)

/-- [seed_engine::program::{seed_engine::program::Program}::source_in_all_slots]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.source_in_all_slots
  (self : program.Program) (count : Std.Usize) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  program.Program.everywhere self program.Use.Source program.Ring.K count

/-- [seed_engine::program::{seed_engine::program::Program}::low]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.low
  (self : program.Program) (w : program.Wire) :
  Result (program.Wire × program.Program)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  match n.ring with
  | program.Ring.Bit =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.Residue =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.K =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.F =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.Z _ =>
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let self1 ← program.Program.need self (¬ n1.sealed)
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.L _ =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.P =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.Six =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.Short =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.P26 =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.Large =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)
  | program.Ring.Large6 =>
    let self1 ← program.Program.need self false
    let self2 ← program.Program.here self1 w
    let i ← program.Program.count self2 w
    let i1 ← program.Program.ready self2 w
    program.Program.node self2 program.Ring.Bit i i1 0#u32 (program.Op.Low w)

/-- [seed_engine::program::{seed_engine::program::Program}::bits]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.bits
  (self : program.Program) (w : program.Wire) (count : Std.Usize) :
  Result program.Program
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Bit
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  program.Program.need self (b && (n1.count = count))

/-- [seed_engine::program::{seed_engine::program::Program}::sum_of]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.sum_of_loop.body
  (parts : Slice program.Wire) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ready : Std.Usize) (known : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize × Std.U32) (program.Program × Std.Usize × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ready, known))
  | some i =>
    let w ← Slice.index_usize parts i
    let self1 ← program.Program.bits self w count
    let w1 ← Slice.index_usize parts i
    let self2 ← program.Program.here self1 w1
    let w2 ← Slice.index_usize parts i
    let i1 ← program.Program.ready self2 w2
    let ready1 ← program.larger ready i1
    let w3 ← Slice.index_usize parts i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self2.plan.nodes w3
    let known1 ← lift (known &&& n.known)
    ok (cont (iter1, self2, ready1, known1))

/-- [seed_engine::program::{seed_engine::program::Program}::sum_of]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.sum_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice program.Wire) (count : Std.Usize) (ready : Std.Usize)
  (known : Std.U32) :
  Result (program.Program × Std.Usize × Std.U32)
  := do
  loop
    (fun (iter1, self1, ready1, known1) => program.Program.sum_of_loop.body
      parts count iter1 self1 ready1 known1)
    (iter, self, ready, known)

/-- [seed_engine::program::{seed_engine::program::Program}::sum_of]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.sum_of
  (self : program.Program) (parts : Slice program.Wire) (one : Bool) :
  Result (program.Wire × program.Program)
  := do
  let w ← Slice.index_usize parts 0#usize
  let count ← program.Program.count self w
  let i := Slice.len parts
  let (self1, ready, known) ←
    program.Program.sum_of_loop { start := 0#usize, «end» := i } self parts
      count 0#usize core.num.U32.MAX
  let v ← alloc.slice.Slice.to_vec program.Wire.Insts.CoreCloneClone parts
  program.Program.node self1 program.Ring.Bit count ready known (program.Op.Sum
    v one)

/-- [seed_engine::program::{seed_engine::program::Program}::given]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.given
  (self : program.Program) (ring : program.Ring) (count : Std.Usize)
  (ready : Std.Usize) (known : Std.U32) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  let b1 ← program.checks ring
  let self1 ← program.Program.need self (((known = 0#u32) || b) && (¬ b1))
  program.Program.node self1 ring count ready known program.Op.Given

/-- [seed_engine::program::{seed_engine::program::Program}::of_set]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.of_set
  (self : program.Program) (set : Std.U32) (count : Std.Usize)
  (ready : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let (known, self1) ← program.Program.knows self (program.Family.One set)
  program.Program.node self1 program.Ring.Bit count ready known
    (program.Op.OfSet set)

/-- [seed_engine::program::{seed_engine::program::Program}::given_public]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.given_public
  (self : program.Program) (count : Std.Usize) (ready : Std.Usize) :
  Result (program.Public × program.Program)
  := do
  program.Program.shown self program.Ring.Bit count ready true

/-- [seed_engine::program::{seed_engine::program::Program}::xor]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.xor
  (self : program.Program) (a : program.Wire) (b : program.Wire) :
  Result (program.Wire × program.Program)
  := do
  let count ← program.Program.count self a
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes a
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes b
  let known ← lift (n.known &&& n1.known)
  let self1 ← program.Program.bits self a count
  let self2 ← program.Program.bits self1 b count
  let self3 ← program.Program.here self2 a
  let self4 ← program.Program.here self3 b
  let i ← program.Program.ready self4 a
  let i1 ← program.Program.ready self4 b
  let i2 ← program.larger i i1
  program.Program.node self4 program.Ring.Bit count i2 known (program.Op.Xor a
    b)

/-- [seed_engine::program::{seed_engine::program::Program}::not]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.not
  (self : program.Program) (a : program.Wire) :
  Result (program.Wire × program.Program)
  := do
  let i ← program.Program.count self a
  let self1 ← program.Program.bits self a i
  let self2 ← program.Program.here self1 a
  let i1 ← program.Program.count self2 a
  let i2 ← program.Program.ready self2 a
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self2.plan.nodes a
  program.Program.node self2 program.Ring.Bit i1 i2 n.known (program.Op.Not a)

/-- [seed_engine::program::{seed_engine::program::Program}::with_public]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.with_public
  (self : program.Program) (a : program.Wire) (p : program.Public)
  (op : program.Op) :
  Result (program.Wire × program.Program)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let self1 ← program.Program.bits self a s.count
  let self2 ← program.Program.here self1 a
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self2.plan.publics p
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq s1.ring program.Ring.Bit
  let self3 ← program.Program.need self2 b
  let i ← program.Program.ready self3 a
  let i1 ← program.Program.ready_public self3 p
  let ready ← program.larger i i1
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self3.plan.nodes a
  program.Program.node self3 program.Ring.Bit s.count ready n.known op

/-- [seed_engine::program::{seed_engine::program::Program}::and]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.and
  (self : program.Program) (a : program.Wire) (p : program.Public) :
  Result (program.Wire × program.Program)
  := do
  program.Program.with_public self a p (program.Op.And a p)

/-- [seed_engine::program::{seed_engine::program::Program}::flip]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.flip
  (self : program.Program) (a : program.Wire) (p : program.Public) :
  Result (program.Wire × program.Program)
  := do
  program.Program.with_public self a p (program.Op.Flip a p)

/-- [seed_engine::program::{seed_engine::program::Program}::concat]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.concat_loop.body
  (parts : Slice (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (count : Std.Usize) (ready : Std.Usize) (known : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize × Std.Usize × Std.U32) (program.Program × Std.Usize × Std.Usize ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, count, ready, known))
  | some i =>
    let (w, _, _) ← Slice.index_usize parts i
    let (_, «from», _) ← Slice.index_usize parts i
    let (_, _, len) ← Slice.index_usize parts i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Bit
    let i1 ← «from» + len
    let i2 ← program.Program.count self w
    let self1 ← program.Program.need self (b && (i1 <= i2))
    let self2 ← program.Program.here self1 w
    let count1 ← count + len
    let i3 ← program.Program.ready self2 w
    let ready1 ← program.larger ready i3
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self2.plan.nodes w
    let known1 ← lift (known &&& n1.known)
    ok (cont (iter1, self2, count1, ready1, known1))

/-- [seed_engine::program::{seed_engine::program::Program}::concat]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.concat_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice (program.Wire × Std.Usize × Std.Usize)) (count : Std.Usize)
  (ready : Std.Usize) (known : Std.U32) :
  Result (program.Program × Std.Usize × Std.Usize × Std.U32)
  := do
  loop
    (fun (iter1, self1, count1, ready1, known1) =>
      program.Program.concat_loop.body parts iter1 self1 count1 ready1 known1)
    (iter, self, count, ready, known)

/-- [seed_engine::program::{seed_engine::program::Program}::concat]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.concat
  (self : program.Program)
  (parts : Slice (program.Wire × Std.Usize × Std.Usize)) :
  Result (program.Wire × program.Program)
  := do
  let i := Slice.len parts
  let (self1, count, ready, known) ←
    program.Program.concat_loop { start := 0#usize, «end» := i } self parts
      0#usize 0#usize core.num.U32.MAX
  let v ←
    alloc.slice.Slice.to_vec (BuiltinClone (program.Wire × Std.Usize ×
      Std.Usize)) parts
  program.Program.node self1 program.Ring.Bit count ready known
    (program.Op.Concat v)

/-- [seed_engine::program::{seed_engine::program::Program}::zeros]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.zeros
  (self : program.Program) (count : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  program.Program.node self program.Ring.Bit count 0#usize core.num.U32.MAX
    program.Op.Zero

/-- [seed_engine::program::{seed_engine::program::Program}::picks]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.picks
  (self : program.Program) (count : Std.Usize) (ready : Std.Usize) :
  Result (program.Picks × program.Program)
  := do
  let (p, self1) ←
    program.Program.shown self program.Ring.Residue count ready true
  ok (p, self1)

/-- [seed_engine::program::{seed_engine::program::Program}::pick]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.pick_loop.body
  («from» : Slice program.Wire) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (ready : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize) (program.Program × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ready))
  | some i =>
    let w ← Slice.index_usize «from» i
    let w1 ← Slice.index_usize «from» i
    let i1 ← program.Program.count self w1
    let self1 ← program.Program.bits self w i1
    let w2 ← Slice.index_usize «from» i
    let self2 ← program.Program.here self1 w2
    let w3 ← Slice.index_usize «from» i
    let i2 ← program.Program.ready self2 w3
    let ready1 ← program.larger ready i2
    ok (cont (iter1, self2, ready1))

/-- [seed_engine::program::{seed_engine::program::Program}::pick]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.pick_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  («from» : Slice program.Wire) (ready : Std.Usize) :
  Result (program.Program × Std.Usize)
  := do
  loop
    (fun (iter1, self1, ready1) => program.Program.pick_loop.body «from» iter1
      self1 ready1)
    (iter, self, ready)

/-- [seed_engine::program::{seed_engine::program::Program}::pick]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.pick
  (self : program.Program) («from» : Slice program.Wire) («by» : program.Picks)
  :
  Result (program.Wire × program.Program)
  := do
  let ready ← program.Program.ready_public self «by»
  let i := Slice.len «from»
  let (self1, ready1) ←
    program.Program.pick_loop { start := 0#usize, «end» := i } self «from»
      ready
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self1.plan.publics «by»
  let v ← alloc.slice.Slice.to_vec program.Wire.Insts.CoreCloneClone «from»
  program.Program.node self1 program.Ring.Bit s.count ready1 0#u32
    (program.Op.Pick v «by»)

/-- [seed_engine::program::{seed_engine::program::Program}::listed]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.listed
  (self : program.Program) (owner : Std.Usize) (ring : program.Ring)
  (count : Std.Usize) (round : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let i ← owner % 32#usize
  let i1 ← 1#u32 <<< i
  let («at», self1) ←
    program.Program.step self round (program.Kind.Input owner) ring count i1
  let i2 ← owner % 32#usize
  let i3 ← 1#u32 <<< i2
  program.Program.masked self1 «at» (program.Family.Known owner 0#u32) i3

/-- [seed_engine::program::{seed_engine::program::Program}::input]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.input
  (self : program.Program) (owner : Std.Usize) (ring : program.Ring)
  (count : Std.Usize) (round : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Residue
  let self1 ← program.Program.need self (b || b1)
  program.Program.listed self1 owner ring count round

/-- [seed_engine::program::{seed_engine::program::Program}::note]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.note
  (self : program.Program) (sender : Std.Usize) (count : Std.Usize)
  (round : Std.Usize) :
  Result ((program.Place × program.Public) × program.Program)
  := do
  program.Program.noted self sender program.Ring.Residue count round

/-- [seed_engine::program::{seed_engine::program::Program}::keep_in]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.keep_in
  (self : program.Program) (form : program.Form) (panel : Std.U32)
  (after : Std.Usize) (slots : Std.U32) :
  Result ((alloc.vec.Vec program.Wire) × program.Program)
  := do
  let ((ring, count, ready), self1) ← program.Program.shape self form
  let b ← program.Form.multiplies form
  let self2 ← program.Program.panel self1 panel b
  let i ← slots >>> self2.plan.terms.slots
  let i1 ← program.Program.slot_of self2 ring
  let i2 ← slots >>> i1
  let i3 ← lift (i2 &&& 1#u32)
  let b1 ← program.Ring.whole ring
  let self3 ←
    program.Program.need self2 ((slots = 0#u32) || (((i = 0#u32) && (i3 =
      0#u32)) && (¬ b1)))
  let i4 ← program.larger ready after
  let i5 ← i4 + 1#usize
  let («at», self4) ←
    program.Program.step self3 i5 program.Kind.Kept ring count panel
  let (out, self5) ←
    program.Program.masked_in self4 «at» program.Family.All 0#u32 slots
  let (slot, self6) ← program.Program.send self5 «at» form
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      out 0#usize
  let l ←
    program.Line.plain (ring, count) form (some w, none) slot rule.KEPT_ROWS
  let v ← alloc.vec.Vec.push self6.plan.lines l
  ok (out, { self6 with plan := { self6.plan with lines := v } })

/-- [seed_engine::program::{seed_engine::program::Program}::keep]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.keep
  (self : program.Program) (form : program.Form) (panel : Std.U32)
  (after : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let (v, self1) ← program.Program.keep_in self form panel after 0#u32
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire) v
      0#usize
  ok (w, self1)

/-- [seed_engine::program::{seed_engine::program::Program}::keep_under]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.keep_under
  (self : program.Program) (form : program.Form) (panel : Std.U32)
  (after : Std.Usize) (drawn : program.Wire) :
  Result ((program.Wire × program.Public) × program.Program)
  := do
  let (t, self1) ← program.Program.shape self form
  let (mask, self2) ← program.Program.low self1 drawn
  let (ring, count, ready) := t
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self2.plan.nodes drawn
  let plain : Bool ←
    match n.op with
    | program.Op.Drawn region _ =>
      do
      let r ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Region) self2.plan.regions region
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
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  if b
  then
    let self3 ← program.Program.need self2 plain
    let self4 ← program.Program.bits self3 mask count
    let b1 ← program.Form.multiplies form
    let self5 ← program.Program.panel self4 panel b1
    let i ← program.larger ready after
    let round ← i + 1#usize
    let («at», self6) ←
      program.Program.step self5 round program.Kind.Kept ring count panel
    let («public», self7) ← program.Program.shown self6 ring count round false
    let (out, self8) ←
      program.Program.node self7 ring count round 0#u32 program.Op.Shown
    let (step, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Step) self8.plan.steps «at»
    let v :=
      index_mut_back
        {
          step
            with
            mask := (some mask),
            out := (some out),
            «public» := (some «public»),
            read := true
        }
    let (slot, self9) ←
      program.Program.send
        { self8 with plan := { self8.plan with steps := v } } «at» form
    let l ←
      program.Line.plain (ring, count) form (some out, none) slot
        rule.KEPT_ROWS
    let v1 ← alloc.vec.Vec.push self9.plan.lines l
    ok ((out, «public»),
      { self9 with plan := { self9.plan with lines := v1 } })
  else
    let self3 ← program.Program.need self2 false
    let self4 ← program.Program.bits self3 mask count
    let b1 ← program.Form.multiplies form
    let self5 ← program.Program.panel self4 panel b1
    let i ← program.larger ready after
    let round ← i + 1#usize
    let («at», self6) ←
      program.Program.step self5 round program.Kind.Kept ring count panel
    let («public», self7) ← program.Program.shown self6 ring count round false
    let (out, self8) ←
      program.Program.node self7 ring count round 0#u32 program.Op.Shown
    let (step, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Step) self8.plan.steps «at»
    let v :=
      index_mut_back
        {
          step
            with
            mask := (some mask),
            out := (some out),
            «public» := (some «public»),
            read := true
        }
    let (slot, self9) ←
      program.Program.send
        { self8 with plan := { self8.plan with steps := v } } «at» form
    let l ←
      program.Line.plain (ring, count) form (some out, none) slot
        rule.KEPT_ROWS
    let v1 ← alloc.vec.Vec.push self9.plan.lines l
    ok ((out, «public»),
      { self9 with plan := { self9.plan with lines := v1 } })

/-- [seed_engine::program::{seed_engine::program::Program}::open]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.open
  (self : program.Program) (form : program.Form) (panel : Std.U32)
  (after : Std.Usize) :
  Result (program.Public × program.Program)
  := do
  let i ← rule.OPEN_ROWS
  let ((_, p), self1) ← program.Program.opened self form panel after i
  ok (p, self1)

/-- [seed_engine::program::{seed_engine::program::Program}::open_parts]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.open_parts_loop.body
  (parts : Slice program.Wire) (ring : program.Ring) (count : Std.Usize)
  (small1 : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (used : Std.U32) (ready : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.U32 × Std.Usize) (program.Program × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ready))
  | some i =>
    let w ← Slice.index_usize parts i
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq node.ring ring
    let i1 ← used >>> node.slot
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← 1#u32 <<< node.slot
    let used1 ← lift (used ||| i3)
    let ready1 ← program.larger ready node.ready
    let self1 ←
      program.Program.need self (((((b && (node.count = count)) && (¬
        node.sealed)) && (i2 = 0#u32)) && small1) && (self.follows || (used1 =
        1#u32)))
    ok (cont (iter1, self1, used1, ready1))

/-- [seed_engine::program::{seed_engine::program::Program}::open_parts]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.open_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice program.Wire) (used : Std.U32) (ready : Std.Usize)
  (ring : program.Ring) (count : Std.Usize) (small1 : Bool) :
  Result (program.Program × Std.Usize)
  := do
  loop
    (fun (iter1, self1, used1, ready1) => program.Program.open_parts_loop.body
      parts ring count small1 iter1 self1 used1 ready1)
    (iter, self, used, ready)

/-- [seed_engine::program::{seed_engine::program::Program}::open_parts]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.open_parts
  (self : program.Program) (parts : Slice program.Wire) (panel : Std.U32)
  (after : Std.Usize) :
  Result (program.Public × program.Program)
  := do
  let b ← core.slice.Slice.is_empty parts
  if b
  then
    program.Program.shown { self with refused := true } program.Ring.Bit
      0#usize 0#usize false
  else
    let w ← Slice.index_usize parts 0#usize
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let w1 ← Slice.index_usize parts 0#usize
    let count ← program.Program.count self w1
    let (ring, small1) ←
      match n.ring with
      | program.Ring.Bit => ok (program.Ring.Bit, true)
      | program.Ring.Residue => ok (program.Ring.Residue, true)
      | program.Ring.K => ok (program.Ring.K, false)
      | program.Ring.F => ok (program.Ring.F, false)
      | program.Ring.Z _ => ok (n.ring, false)
      | program.Ring.L _ => ok (n.ring, false)
      | program.Ring.P => ok (program.Ring.P, false)
      | program.Ring.Six => ok (program.Ring.Six, false)
      | program.Ring.Short => ok (program.Ring.Short, true)
      | program.Ring.P26 => ok (program.Ring.P26, false)
      | program.Ring.Large => ok (program.Ring.Large, false)
      | program.Ring.Large6 => ok (program.Ring.Large6, false)
    let i := Slice.len parts
    let (self1, ready) ←
      program.Program.open_parts_loop { start := 0#usize, «end» := i } self
        parts 0#u32 after ring count small1
    let w2 ← Slice.index_usize parts 0#usize
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self1.plan.nodes w2
    let w3 ← Slice.index_usize parts 0#usize
    let f ← program.Form.impl.linear w3
    let i1 ← rule.OPEN_ROWS
    let ((place, «public»), self2) ←
      program.Program.opened { self1 with slot := n1.slot, packs := false } f
        panel ready i1
    let i2 := alloc.vec.Vec.len self2.plan.lines
    let line ← i2 - 1#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice program.Wire) parts
        { start := 1#usize }
    let v ← alloc.slice.Slice.to_vec program.Wire.Insts.CoreCloneClone s
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Step) self2.plan.steps place
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice program.Wire) parts
        { start := 1#usize }
    let v1 ← alloc.slice.Slice.to_vec program.Wire.Insts.CoreCloneClone s2
    let (l, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Line) self2.plan.lines line
    let v2 := index_mut_back { s1 with parts := v }
    let v3 := index_mut_back1 { l with parts := v1 }
    ok («public»,
      {
        self2
          with
          plan := { self2.plan with steps := v2, lines := v3 },
          slot := self.slot,
          packs := self.packs
      })

/-- [seed_engine::program::{seed_engine::program::Program}::open_dot]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.open_dot
  (self : program.Program) (dot : program.Dot) (linear : Option program.Wire)
  (panel : Std.U32) (after : Std.Usize) :
  Result (program.Public × program.Program)
  := do
  let ((ring, count, ready), self1) ← program.Program.dotted self dot linear
  let self2 ← program.Program.panel self1 panel true
  let i ← program.larger ready after
  let round ← i + 1#usize
  let («at», self3) ←
    program.Program.step self2 round program.Kind.Open ring count panel
  let («public», self4) ← program.Program.shown self3 ring count round false
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self4.plan.steps «at»
  let v := index_mut_back { s with «public» := (some «public») }
  let i1 ← rule.OPEN_ROWS
  let self5 ←
    program.Program.dot_line
      { self4 with plan := { self4.plan with steps := v } } «at» dot linear i1
  ok («public», self5)

/-- [seed_engine::program::{seed_engine::program::Program}::loose]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.loose
  (self : program.Program) (ring : program.Ring) (count : Std.Usize)
  (target : Std.Usize) (panel : Std.U32) (round : Std.Usize) :
  Result ((program.Place × program.Wire) × program.Program)
  := do
  let targets ←
    lift (self.plan.parties.preparers ||| self.plan.parties.outsiders)
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.K
  let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.F
  let i ← target % 32#usize
  let i1 ← targets >>> i
  let i2 ← lift (i1 &&& 1#u32)
  let self1 ←
    program.Program.need self (((b || b1) && (target < 32#usize)) && (i2 =
      1#u32))
  let self2 ← program.Program.panel self1 panel true
  let self3 ← program.Program.need self2 (self2.slot = 0#usize)
  let («at», self4) ←
    program.Program.step self3 round (program.Kind.Loose target) ring count
      panel
  let (mask, self5) ←
    program.Program.drawn self4 program.Use.Mask program.Family.All ring count
  let (n, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Node) self5.plan.nodes mask
  let (s, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self5.plan.steps «at»
  let v := index_mut_back { n with sealed := true }
  let v1 := index_mut_back1 { s with mask := (some mask) }
  ok ((«at», mask),
    { self5 with plan := { self5.plan with nodes := v, steps := v1 } })

/-- [seed_engine::program::{seed_engine::program::Program}::sum]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.sum
  (self : program.Program) (senders : Std.U32) (count : Std.Usize)
  (round : Std.Usize) :
  Result ((program.Place × program.Public) × program.Program)
  := do
  let («at», self1) ←
    program.Program.step self round program.Kind.Sum program.Ring.Residue count
      senders
  let («public», self2) ←
    program.Program.shown self1 program.Ring.Residue count round false
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self2.plan.steps «at»
  let v := index_mut_back { s with «public» := (some «public») }
  ok ((«at», «public»), { self2 with plan := { self2.plan with steps := v } })

/-- [seed_engine::program::{seed_engine::program::Program}::cut]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.cut
  (self : program.Program) (senders : Std.U32) (count : Std.Usize)
  (cut : program.Cut) (round : Std.Usize) :
  Result ((program.Place × program.Public × program.Public) × program.Program)
  := do
  let b ← core.num.Usize.is_multiple_of count cut.group
  let i ← 1#u32 <<< 13#i32
  let self1 ←
    program.Program.need self ((((((cut.group > 0#usize) && b) && (0#usize <
      cut.kept)) && (cut.kept <= cut.bits)) && (cut.bits <= 13#usize)) &&
      (cut.offset < i))
  let («at», self2) ←
    program.Program.step self1 round (program.Kind.Cut cut)
      program.Ring.Residue count senders
  let i1 ← program.larger cut.group 1#usize
  let i2 ← count / i1
  let i3 ← core.num.U32.count_ones senders
  let i4 ← lift (UScalar.cast .Usize i3)
  let groups ← i2 * i4
  let («public», self3) ←
    program.Program.shown self2 program.Ring.Residue count round false
  let (voids, self4) ←
    program.Program.shown self3 program.Ring.Bit groups round false
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) self4.plan.steps «at»
  let v := index_mut_back { s with «public» := (some «public») }
  let (s1, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      program.Step) v «at»
  let v1 := index_mut_back1 { s1 with voids := (some voids) }
  ok ((«at», «public», voids),
    { self4 with plan := { self4.plan with steps := v1 } })

/-- [seed_engine::program::{seed_engine::program::Program}::claim]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.claim_loop.body
  (self : program.Program) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (known : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32)
    (program.Program × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, known))
  | some i =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes a
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes b
    let i1 ← lift (n.known &&& n1.known)
    let known1 ← lift (known &&& i1)
    ok (cont (iter1, known1))

/-- [seed_engine::program::{seed_engine::program::Program}::claim]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.claim_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (known : Std.U32) :
  Result (program.Program × Std.U32)
  := do
  loop
    (fun (iter1, known1) => program.Program.claim_loop.body self v iter1
      known1)
    (iter, known)

/-- [seed_engine::program::{seed_engine::program::Program}::claim]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.claim
  (self : program.Program) (form : program.Form) : Result program.Program := do
  let ((ring, count, _), self1) ← program.Program.shape self form
  let i := alloc.vec.Vec.len form.products
  let (self2, known) ←
    program.Program.claim_loop { start := 0#usize, «end» := i } self1
      form.products core.num.U32.MAX
  let (self3, o, known1) ←
    match form.linear with
    | none => ok (self2, none, known)
    | some w =>
      do
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self2.plan.nodes w
      let known2 ← lift (known &&& n.known)
      ok (self2, some w, known2)
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
  let self4 ← program.Program.need self3 (b && (known1 != 0#u32))
  let rule1 ← rule.CLAIMS
  let l ←
    program.Line.plain (ring, count) { form with linear := o } (none, none)
      (some self4.slot) rule1
  let v ← alloc.vec.Vec.push self4.plan.lines l
  ok { self4 with plan := { self4.plan with lines := v } }

/-- [seed_engine::program::{seed_engine::program::Program}::tie_parts]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.tie_parts_loop.body
  (sides : Slice program.Wire) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let w ← Slice.index_usize sides i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Residue
    let b1 ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring program.Ring.Short
    let w1 ← Slice.index_usize sides 0#usize
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w1
    let b2 ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring n1.ring
    let self1 ← program.Program.need self (b2 && (b || b1))
    ok (cont (iter1, self1))

/-- [seed_engine::program::{seed_engine::program::Program}::tie_parts]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.tie_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (sides : Slice program.Wire) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.tie_parts_loop.body sides iter1
      self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::tie_parts]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.tie_parts
  (self : program.Program) (sides : Slice program.Wire) :
  Result (program.Tie × program.Program)
  := do
  let b ← core.slice.Slice.is_empty sides
  let self1 ← program.Program.need self (¬ b)
  let i := Slice.len sides
  let self2 ←
    program.Program.tie_parts_loop { start := 0#usize, «end» := i } self1 sides
  let v ← alloc.slice.Slice.to_vec program.Wire.Insts.CoreCloneClone sides
  let v1 ← alloc.vec.Vec.push self2.plan.ties v
  let i1 := alloc.vec.Vec.len v1
  let i2 ← i1 - 1#usize
  ok (i2, { self2 with plan := { self2.plan with ties := v1 } })

/-- [seed_engine::program::{seed_engine::program::Program}::factors]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.factors
  (self : program.Program) (count : Std.Usize) (ready : Std.Usize) :
  Result (program.Factors × program.Program)
  := do
  let i ← program.larger self.plan.factors_ready ready
  let v ← alloc.vec.Vec.push self.plan.factors count
  let i1 := alloc.vec.Vec.len v
  let i2 ← i1 - 1#usize
  ok (program.Factors.Given i2,
    { self with plan := { self.plan with factors := v, factors_ready := i } })

/-- [seed_engine::program::{seed_engine::program::Program}::numbers]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.numbers_loop.body
  (owner : Std.Usize) (bits : Slice (program.Wire × Std.U32))
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (total : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.U64) (program.Program × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, total))
  | some i =>
    let (w, _) ← Slice.index_usize bits i
    let self1 ← program.Program.bits self w count
    let (w1, _) ← Slice.index_usize bits i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self1.plan.nodes w1
    let i1 ← owner % 32#usize
    let i2 ← n.known >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let self2 ← program.Program.need self1 (i3 = 1#u32)
    let (_, i4) ← Slice.index_usize bits i
    let i5 ← lift (UScalar.cast .U64 i4)
    let total1 ← total + i5
    ok (cont (iter1, self2, total1))

/-- [seed_engine::program::{seed_engine::program::Program}::numbers]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (owner : Std.Usize) (bits : Slice (program.Wire × Std.U32))
  (count : Std.Usize) (total : Std.U64) :
  Result (program.Program × Std.U64)
  := do
  loop
    (fun (iter1, self1, total1) => program.Program.numbers_loop.body owner bits
      count iter1 self1 total1)
    (iter, self, total)

/-- [seed_engine::program::{seed_engine::program::Program}::numbers]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.numbers
  (self : program.Program) (owner : Std.Usize)
  (bits : Slice (program.Wire × Std.U32)) (factors : program.Factors) :
  Result program.Program
  := do
  let (p, i, b, b1, p1, g, o, b2, b3, factors1, count, modulus) ←
    match factors with
    | program.Factors.Direct tie a =>
      do
      let i1 ← program.Plan.modulus self.plan tie
      let m ← Array.index_usize program.MODULI i1
      let self1 ← program.Program.need self (a < m.value)
      let i2 ← program.Plan.tied self1.plan tie
      let i3 ← program.Plan.modulus self1.plan tie
      ok (self1.plan, self1.slot, self1.follows, self1.packs, self1.name,
        self1.growth, self1.wide, self1.hides, self1.refused,
        program.Factors.Direct tie a, i2, i3)
    | program.Factors.Given slot =>
      do
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.plan.factors slot
      ok (self.plan, self.slot, self.follows, self.packs, self.name,
        self.growth, self.wide, self.hides, self.refused, factors, i1, 0#usize)
  let i1 := Slice.len bits
  let (self1, total) ←
    program.Program.numbers_loop { start := 0#usize, «end» := i1 }
      {
        plan := p,
        slot := i,
        follows := b,
        packs := b1,
        «name» := p1,
        growth := g,
        wide := o,
        hides := b2,
        refused := b3
      } owner bits count 0#u64
  let m ← Array.index_usize program.MODULI modulus
  let i2 ← 1#u64 <<< m.bits
  let i3 ← owner % 32#usize
  let i4 ← self1.plan.parties.preparers >>> i3
  let i5 ← lift (i4 &&& 1#u32)
  let self2 ←
    program.Program.need self1 (((owner < 32#usize) && (total < i2)) && (i5 =
      1#u32))
  let v ← alloc.slice.Slice.to_vec (BuiltinClone (program.Wire × Std.U32)) bits
  let v1 ←
    alloc.vec.Vec.push self2.plan.numbers
      ({ owner, count, bits := v, factors := factors1, modulus } :
      program.Numbers)
  ok { self2 with plan := { self2.plan with numbers := v1 } }

/-- [seed_engine::program::{seed_engine::program::Plan}::deals]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Plan.deals_loop.body
  (v : alloc.vec.Vec program.Numbers) (owners : Std.U32) (modulus : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v i
    let i1 ← n.owner % 32#usize
    let i2 ← owners >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    let b : Bool ←
      if i3 = 1#u32
      then
        do
        let n1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Numbers) v i
        ok (n1.modulus = modulus)
      else ok false
    ok (cont (iter1, out || b))

/-- [seed_engine::program::{seed_engine::program::Plan}::deals]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Plan.deals_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (owners : Std.U32) (modulus : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => program.Plan.deals_loop.body v owners modulus iter1
      out1)
    (iter, out)

/-- [seed_engine::program::{seed_engine::program::Plan}::deals]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Plan.deals
  (self : program.Plan) (owners : Std.U32) (modulus : Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.numbers
  program.Plan.deals_loop { start := 0#usize, «end» := i } self.numbers owners
    modulus false

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (slots : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (i6 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (after : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done after)
  | some k1 =>
    let v11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v5 i6
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v11 k1
    let i7 ←
      program.Program.ready
        {
          plan :=
            {
              terms := { n := i, f := i1, holders := a, long := l, slots },
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i2,
              own_wires := i3,
              link := o,
              weighed := i4,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          slot := i5,
          follows := b2,
          packs := b3,
          «name» := p1,
          growth := g,
          wide := o3,
          hides := b4,
          refused := b5
        } w
    let after1 ← program.larger after i7
    ok (cont (iter1, after1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (slots : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (after : Std.Usize) (i6 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, after1) => program.Program.add_link_loop0_loop0.body i i1 a l
      slots p v v1 v2 v3 v4 v5 v6 v7 i2 i3 o i4 v8 b v9 b1 v10 o1 o2 i5 b2 b3
      p1 g o3 b4 b5 i6 iter1 after1)
    (iter, after)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (slots : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (iter : core.ops.range.Range Std.Usize) (after : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done after)
  | some i6 =>
    let v11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v5 i6
    let i7 := alloc.vec.Vec.len v11
    let after1 ←
      program.Program.add_link_loop0_loop0 { start := 0#usize, «end» := i7 } i
        i1 a l slots p v v1 v2 v3 v4 v5 v6 v7 i2 i3 o i4 v8 b v9 b1 v10 o1 o2
        i5 b2 b3 p1 g o3 b4 b5 after i6
    ok (cont (iter1, after1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (slots : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (after : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, after1) => program.Program.add_link_loop0.body i i1 a l slots
      p v v1 v2 v3 v4 v5 v6 v7 i2 i3 o i4 v8 b v9 b1 v10 o1 o2 i5 b2 b3 p1 g o3
      b4 b5 iter1 after1)
    (iter, after)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop1_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (slots : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (i6 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (after : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done after)
  | some b6 =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v6 i6
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) n.bits b6
    let i7 ←
      program.Program.ready
        {
          plan :=
            {
              terms := { n := i, f := i1, holders := a, long := l, slots },
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i2,
              own_wires := i3,
              link := o,
              weighed := i4,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          slot := i5,
          follows := b2,
          packs := b3,
          «name» := p1,
          growth := g,
          wide := o3,
          hides := b4,
          refused := b5
        } w
    let after1 ← program.larger after i7
    ok (cont (iter1, after1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (slots : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (after : Std.Usize) (i6 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, after1) => program.Program.add_link_loop1_loop0.body i i1 a l
      slots p v v1 v2 v3 v4 v5 v6 v7 i2 i3 o i4 v8 b v9 b1 v10 o1 o2 i5 b2 b3
      p1 g o3 b4 b5 i6 iter1 after1)
    (iter, after)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (slots : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (iter : core.ops.range.Range Std.Usize) (after : Std.Usize)
  (owners : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U32)
    (Std.Usize × Std.U32))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (after, owners))
  | some i6 =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v6 i6
    let i7 ← n.owner % 32#usize
    let i8 ← 1#u32 <<< i7
    let owners1 ← lift (owners ||| i8)
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v6 i6
    let i9 := alloc.vec.Vec.len n1.bits
    let after1 ←
      program.Program.add_link_loop1_loop0 { start := 0#usize, «end» := i9 } i
        i1 a l slots p v v1 v2 v3 v4 v5 v6 v7 i2 i3 o i4 v8 b v9 b1 v10 o1 o2
        i5 b2 b3 p1 g o3 b4 b5 after i6
    ok (cont (iter1, after1, owners1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (slots : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (o : Option program.Link) (i4 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i5 : Std.Usize) (b2 : Bool) (b3 : Bool) (p1 : (Std.Usize × Std.Usize))
  (g : program.runs.Growth) (o3 : Option Std.Usize) (b4 : Bool) (b5 : Bool)
  (after : Std.Usize) (owners : Std.U32) :
  Result (Std.Usize × Std.U32)
  := do
  loop
    (fun (iter1, after1, owners1) => program.Program.add_link_loop1.body i i1 a
      l slots p v v1 v2 v3 v4 v5 v6 v7 i2 i3 o i4 v8 b v9 b1 v10 o1 o2 i5 b2 b3
      p1 g o3 b4 b5 iter1 after1 owners1)
    (iter, after, owners)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 4:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop2.body
  (owners : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire)))
    (program.Program × (alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire ×
    program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, nu))
  | some i =>
    let i1 ← i / 2#usize
    let owner ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        owners i1
    let i2 ← i % 2#usize
    let m ← Array.index_usize program.MODULI i2
    let i3 ← 1#u32 <<< owner
    let i4 ← i % 2#usize
    let b ← program.Plan.deals self.plan i3 i4
    if b
    then
      let (value, self1) ←
        program.Program.source self (program.Family.Known owner 0#u32) 
          m.ring m.sums
      let i5 ← i % 2#usize
      let i6 ← m.bits * m.sums
      let (w, self2) ←
        program.Program.input self1 owner program.Ring.Bit i6 1#usize
      let nu1 ← alloc.vec.Vec.push nu (owner, i5, value, w)
      ok (cont (iter1, self2, nu1))
    else ok (cont (iter1, self, nu))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 4:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop2
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (owners : alloc.vec.Vec Std.Usize)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire)) :
  Result (program.Program × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    program.Wire × program.Wire)))
  := do
  loop
    (fun (iter1, self1, nu1) => program.Program.add_link_loop2.body owners
      iter1 self1 nu1)
    (iter, self, nu)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 5:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop3.body
  (after : Std.Usize)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (gaps : alloc.vec.Vec program.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Sums)) (program.Program × (alloc.vec.Vec
    program.Sums)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, gaps))
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × program.Wire × program.Wire)) nu i
    let (_, i1, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × program.Wire × program.Wire)) nu i
    let m ← Array.index_usize program.MODULI i1
    let (owner, modulus, nu1, nu_bits) := t
    let i2 ← after + 2#usize
    let ((note, _), self1) ← program.Program.noted self owner m.ring m.sums i2
    let i3 ← m.quotient * m.sums
    let i4 ← after + 2#usize
    let (quotients, self2) ←
      program.Program.input self1 owner program.Ring.Bit i3 i4
    let gaps1 ←
      alloc.vec.Vec.push gaps
        ({ modulus, nu := nu1, nu_bits, gaps := note, quotients } :
        program.Sums)
    ok (cont (iter1, self2, gaps1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 5:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop3
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (after : Std.Usize)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire))
  (gaps : alloc.vec.Vec program.Sums) :
  Result (program.Program × (alloc.vec.Vec program.Sums))
  := do
  loop
    (fun (iter1, self1, gaps1) => program.Program.add_link_loop3.body after nu
      iter1 self1 gaps1)
    (iter, self, gaps)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 7:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop4_loop0.body
  (self : program.Program) (owners : alloc.vec.Vec Std.Usize)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire))
  (gaps : alloc.vec.Vec program.Sums) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec program.Sums)
  (leaves : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Sums) × Std.Usize) ((alloc.vec.Vec program.Sums) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, leaves))
  | some k1 =>
    let (i1, _, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × program.Wire × program.Wire)) nu k1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        owners i
    if i1 = i2
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Sums) gaps k1
      let sums1 ← alloc.vec.Vec.push sums s
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Sums) gaps k1
      let i3 ← program.Program.count self s1.nu_bits
      let i4 ← core.num.Usize.div_ceil i3 64#usize
      let i5 ← 64#usize * i4
      let leaves1 ← leaves + i5
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Sums) gaps k1
      let i6 ← program.Program.count self s2.quotients
      let i7 ← core.num.Usize.div_ceil i6 64#usize
      let i8 ← 64#usize * i7
      let leaves2 ← leaves1 + i8
      ok (cont (iter1, sums1, leaves2))
    else ok (cont (iter1, sums, leaves))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 7:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (owners : alloc.vec.Vec Std.Usize)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire))
  (gaps : alloc.vec.Vec program.Sums) (i : Std.Usize)
  (sums : alloc.vec.Vec program.Sums) (leaves : Std.Usize) :
  Result ((alloc.vec.Vec program.Sums) × Std.Usize)
  := do
  loop
    (fun (iter1, sums1, leaves1) => program.Program.add_link_loop4_loop0.body
      self owners nu gaps i iter1 sums1 leaves1)
    (iter, sums, leaves)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 8:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop4_loop1.body
  (v : alloc.vec.Vec program.Numbers) (owners : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec Std.Usize) (count : Std.Usize) (leaves : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numbers, count, leaves))
  | some l =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        owners i
    if n.owner = i1
    then
      let numbers1 ← alloc.vec.Vec.push numbers l
      let count1 ← count + n.count
      let i2 ← core.num.Usize.div_ceil n.count 64#usize
      let i3 ← 64#usize * i2
      let i4 := alloc.vec.Vec.len n.bits
      let i5 ← i3 * i4
      let leaves1 ← leaves + i5
      ok (cont (iter1, numbers1, count1, leaves1))
    else ok (cont (iter1, numbers, count, leaves))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 8:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop4_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (owners : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (numbers : alloc.vec.Vec Std.Usize) (count : Std.Usize) (leaves : Std.Usize)
  :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, numbers1, count1, leaves1) =>
      program.Program.add_link_loop4_loop1.body v owners i iter1 numbers1
      count1 leaves1)
    (iter, numbers, count, leaves)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop body 6:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_link_loop4.body
  (after : Std.Usize) (slots : Std.Usize) (owners : alloc.vec.Vec Std.Usize)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire))
  (gaps : alloc.vec.Vec program.Sums) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (dealers : alloc.vec.Vec program.Dealer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Dealer)) (program.Program × (alloc.vec.Vec
    program.Dealer)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, dealers))
  | some i =>
    let i1 := alloc.vec.Vec.len gaps
    let (sums, leaves) ←
      program.Program.add_link_loop4_loop0 { start := 0#usize, «end» := i1 }
        self owners nu gaps i (alloc.vec.Vec.new program.Sums) 0#usize
    let i2 := alloc.vec.Vec.len self.plan.numbers
    let (numbers, count, leaves1) ←
      program.Program.add_link_loop4_loop1 { start := 0#usize, «end» := i2 }
        self.plan.numbers owners i (alloc.vec.Vec.new Std.Usize) 0#usize leaves
    let i3 ← program.MOST_NUMBERS
    let self1 ← program.Program.need self (count <= i3)
    let i4 ← core.num.Usize.next_power_of_two leaves1
    let i5 ← core.num.Usize.trailing_zeros i4
    let depth ← lift (UScalar.cast .Usize i5)
    let ready ← after + 4#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        owners i
    let i7 ← depth + 1#usize
    let i8 ← depth * i7
    let (_, self2) ← program.Program.listed self1 i6 program.Ring.K i8 ready
    let i9 := alloc.vec.Vec.len self2.plan.steps
    let i10 ← i9 - 1#usize
    let (left, self3) ←
      program.Program.given self2 program.Ring.K depth ready 0#u32
    let (right, self4) ←
      program.Program.given self3 program.Ring.K depth ready 0#u32
    let (claims, self5) ←
      program.Program.given self4 program.Ring.K depth ready 0#u32
    let (last, self6) ←
      program.Program.given self5 program.Ring.K slots ready 0#u32
    let form ← program.Form.product left right none
    let rule1 ← rule.TREE_PRODUCTS
    let l ←
      program.Line.plain (program.Ring.K, depth) form (some claims, none) (some
        0#usize) rule1
    let v ← alloc.vec.Vec.push self6.plan.lines l
    let form1 ← program.Form.impl.linear last
    let rule2 ← rule.TREE_LAST
    let l1 ←
      program.Line.plain (program.Ring.K, 1#usize) form1 (none, none) none
        rule2
    let v1 ← alloc.vec.Vec.push v l1
    let owner ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        owners i
    let dealers1 ←
      alloc.vec.Vec.push dealers
        ({ owner, numbers, sums, depth, list := i10, left, right, claims, last
         } : program.Dealer)
    ok (cont (iter1, { self6 with plan := { self6.plan with lines := v1 } },
      dealers1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]: loop 6:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_link_loop4
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (after : Std.Usize) (slots : Std.Usize) (owners : alloc.vec.Vec Std.Usize)
  (nu : alloc.vec.Vec (Std.Usize × Std.Usize × program.Wire × program.Wire))
  (gaps : alloc.vec.Vec program.Sums) (dealers : alloc.vec.Vec program.Dealer)
  :
  Result (program.Program × (alloc.vec.Vec program.Dealer))
  := do
  loop
    (fun (iter1, self1, dealers1) => program.Program.add_link_loop4.body after
      slots owners nu gaps iter1 self1 dealers1)
    (iter, self, dealers)

/-- [seed_engine::program::{seed_engine::program::Program}::add_link]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.add_link
  (self : program.Program) : Result program.Program := do
  let after ← program.larger 1#usize self.plan.factors_ready
  let i := alloc.vec.Vec.len self.plan.ties
  let after1 ←
    program.Program.add_link_loop0 { start := 0#usize, «end» := i }
      self.plan.terms.n self.plan.terms.f self.plan.terms.holders
      self.plan.terms.long self.plan.terms.slots self.plan.parties
      self.plan.nodes self.plan.steps self.plan.publics self.plan.lines
      self.plan.regions self.plan.ties self.plan.numbers self.plan.factors
      self.plan.factors_ready self.plan.own_wires self.plan.link
      self.plan.weighed self.plan.folds self.plan.run self.plan.checks
      self.plan.covered self.plan.rounds self.plan.firm self.plan.seals
      self.slot self.follows self.packs self.name self.growth self.wide
      self.hides self.refused after
  let i1 := alloc.vec.Vec.len self.plan.numbers
  let (after2, owners) ←
    program.Program.add_link_loop1 { start := 0#usize, «end» := i1 }
      self.plan.terms.n self.plan.terms.f self.plan.terms.holders
      self.plan.terms.long self.plan.terms.slots self.plan.parties
      self.plan.nodes self.plan.steps self.plan.publics self.plan.lines
      self.plan.regions self.plan.ties self.plan.numbers self.plan.factors
      self.plan.factors_ready self.plan.own_wires self.plan.link
      self.plan.weighed self.plan.folds self.plan.run self.plan.checks
      self.plan.covered self.plan.rounds self.plan.firm self.plan.seals
      self.slot self.follows self.packs self.name self.growth self.wide
      self.hides self.refused after1 0#u32
  let owners1 ← program.members owners
  let rule1 ← rule.COIN_ROWS
  let i2 := alloc.vec.Vec.len owners1
  let i3 ← 2#usize * i2
  let (self1, nu) ←
    program.Program.add_link_loop2 { start := 0#usize, «end» := i3 } self
      owners1 (alloc.vec.Vec.new (Std.Usize × Std.Usize × program.Wire ×
      program.Wire))
  let (coin, self2) ←
    program.Program.source self1 program.Family.All program.Ring.K 1#usize
  let f ← program.Form.impl.linear coin
  let ((first, _), self3) ←
    program.Program.opened self2 f self.plan.parties.narrow after2 rule1
  let i4 := alloc.vec.Vec.len nu
  let (self4, gaps) ←
    program.Program.add_link_loop3 { start := 0#usize, «end» := i4 } self3
      after2 nu (alloc.vec.Vec.new program.Sums)
  let (coin1, self5) ←
    program.Program.source self4 program.Family.All program.Ring.K 1#usize
  let f1 ← program.Form.impl.linear coin1
  let i5 ← after2 + 2#usize
  let ((second, _), self6) ←
    program.Program.opened self5 f1 self.plan.parties.narrow i5 rule1
  let i6 := alloc.vec.Vec.len owners1
  let (self7, dealers) ←
    program.Program.add_link_loop4 { start := 0#usize, «end» := i6 } self6
      after2 self.plan.terms.slots owners1 nu gaps (alloc.vec.Vec.new
      program.Dealer)
  ok
    {
      self7
        with
        plan :=
          {
            self7.plan
              with
              link :=
                (some
                  {
                    after := after2,
                    coins := (Array.make 2#usize [ first, second ]),
                    dealers
                  })
          }
    }

/-- [seed_engine::program::{seed_engine::program::Program}::lines_of]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.lines_of_loop.body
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

/-- [seed_engine::program::{seed_engine::program::Program}::lines_of]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.lines_of_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => program.Program.lines_of_loop.body iter1 all1)
    (iter, all)

/-- [seed_engine::program::{seed_engine::program::Program}::lines_of]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.lines_of
  (self : program.Program) (p : (program.Ring × program.Ring))
  (pack : Std.Usize) (levels : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize) × Bool)
  := do
  let (small1, ring) := p
  let i := alloc.vec.Vec.len self.plan.lines
  let all := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := alloc.vec.Vec.len self.plan.lines
  let all1 ←
    program.Program.lines_of_loop { start := 0#usize, «end» := i1 } all
  let s := alloc.vec.Vec.deref all1
  let (of_small, of_whole, groups, single) ←
    program.Program.sorted self s small1 ring pack
  let counts ←
    if self.plan.terms.slots > 1#usize
    then
      let s1 := alloc.vec.Vec.deref all1
      program.spread.Program.most_in_slots self s1 p pack
    else ok (groups, single)
  let (blocks, split) ← program.Program.eights self ring pack counts levels
  ok (of_small, of_whole, blocks, split)

/-- [seed_engine::program::{seed_engine::program::Program}::unpacked]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.unpacked_loop0.body
  (v : alloc.vec.Vec program.Shown) (iter : core.ops.range.Range Std.Usize)
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
        v i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
        v i
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq s1.ring program.Ring.Residue
    ok (cont (iter1, out || (s.given && b)))

/-- [seed_engine::program::{seed_engine::program::Program}::unpacked]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.unpacked_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Shown)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => program.Program.unpacked_loop0.body v iter1 out1)
    (iter, out)

/-- [seed_engine::program::{seed_engine::program::Program}::unpacked]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.unpacked_loop1.body
  (p : program.Parties) (v : alloc.vec.Vec program.Step)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let (r, b) ←
      match step.ring with
      | program.Ring.Bit => ok (program.Ring.Bit, true)
      | program.Ring.Residue => ok (program.Ring.Residue, false)
      | program.Ring.K => ok (program.Ring.K, false)
      | program.Ring.F => ok (program.Ring.F, false)
      | program.Ring.Z _ => ok (step.ring, true)
      | program.Ring.L _ => ok (step.ring, false)
      | program.Ring.P => ok (program.Ring.P, false)
      | program.Ring.Six => ok (program.Ring.Six, false)
      | program.Ring.Short => ok (program.Ring.Short, false)
      | program.Ring.P26 => ok (program.Ring.P26, false)
      | program.Ring.Large => ok (program.Ring.Large, false)
      | program.Ring.Large6 => ok (program.Ring.Large6, false)
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq r program.Ring.Residue
    let b2 ←
      program.Kind.Insts.CoreCmpPartialEqKind.eq step.kind program.Kind.Open
    let b3 := core.option.Option.is_some step.form
    let b4 := core.option.Option.is_none step.packed
    ok (cont (iter1, out || (((b3 && b4) && (b || (b1 && b2))) && (step.senders
      = p.preparers))))

/-- [seed_engine::program::{seed_engine::program::Program}::unpacked]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.unpacked_loop1
  (iter : core.ops.range.Range Std.Usize) (p : program.Parties)
  (v : alloc.vec.Vec program.Step) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => program.Program.unpacked_loop1.body p v iter1 out1)
    (iter, out)

/-- [seed_engine::program::{seed_engine::program::Program}::unpacked]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.unpacked (self : program.Program) : Result Bool := do
  let i := alloc.vec.Vec.len self.plan.publics
  let out ←
    program.Program.unpacked_loop0 { start := 0#usize, «end» := i }
      self.plan.publics false
  let i1 := alloc.vec.Vec.len self.plan.steps
  program.Program.unpacked_loop1 { start := 0#usize, «end» := i1 }
    self.plan.parties self.plan.steps out

/-- [seed_engine::program::{seed_engine::program::Program}::fit_loose]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.fit_loose_loop.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (loose : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done loose)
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
    ok (cont (iter1, loose || b))

/-- [seed_engine::program::{seed_engine::program::Program}::fit_loose]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.fit_loose_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (loose : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, loose1) => program.Program.fit_loose_loop.body v iter1 loose1)
    (iter, loose)

/-- [seed_engine::program::{seed_engine::program::Program}::fit_loose]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.fit_loose
  (self : program.Program) : Result program.Program := do
  let b ← program.Program.later self
  let b1 ← program.Program.unpacked self
  let i := alloc.vec.Vec.len self.plan.steps
  let loose ←
    program.Program.fit_loose_loop { start := 0#usize, «end» := i }
      self.plan.steps false
  program.Program.need self (¬ ((loose && (b || b1)) && (self.plan.terms.slots
    > 1#usize)))

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.outside_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i
    match n.op with
    | program.Op.Drawn _ _ =>
      let self1 ← program.Program.need self true
      ok (cont (iter1, self1))
    | program.Op.Second _ _ =>
      let self1 ← program.Program.need self true
      ok (cont (iter1, self1))
    | program.Op.Low _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Sum _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Given =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.OfSet _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Shown =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Xor _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Not _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.And _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Flip _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Concat _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Pick _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Zero =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.outside_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.outside_loop0.body iter1 self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.outside_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Region)) (alloc.vec.Vec program.Region))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Region) v i
    let v1 := index_mut_back { r with stream := program.Use.Release }
    ok (cont (iter1, v1))

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.outside_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region) :
  Result (alloc.vec.Vec program.Region)
  := do
  loop
    (fun (iter1, v1) => program.Program.outside_loop1.body iter1 v1)
    (iter, v)

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop body 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.outside_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i
    match n.op with
    | program.Op.Drawn _ _ =>
      let self1 ← program.Program.need self true
      ok (cont (iter1, self1))
    | program.Op.Second _ _ =>
      let self1 ← program.Program.need self true
      ok (cont (iter1, self1))
    | program.Op.Low _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Sum _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Given =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.OfSet _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Shown =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Xor _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Not _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.And _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Flip _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Concat _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Pick _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Zero =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.outside_loop2
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.outside_loop2.body iter1 self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop body 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.outside_loop3.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Region)) (alloc.vec.Vec program.Region))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Region) v i
    let v1 := index_mut_back { r with stream := program.Use.Release }
    ok (cont (iter1, v1))

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop 3:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.outside_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region) :
  Result (alloc.vec.Vec program.Region)
  := do
  loop
    (fun (iter1, v1) => program.Program.outside_loop3.body iter1 v1)
    (iter, v)

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop body 4:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.outside_loop4.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i
    match n.op with
    | program.Op.Drawn _ _ =>
      let self1 ← program.Program.need self true
      ok (cont (iter1, self1))
    | program.Op.Second _ _ =>
      let self1 ← program.Program.need self true
      ok (cont (iter1, self1))
    | program.Op.Low _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Sum _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Given =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.OfSet _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Shown =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Xor _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Not _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.And _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Flip _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Concat _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Pick _ _ =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))
    | program.Op.Zero =>
      let self1 ← program.Program.need self false
      ok (cont (iter1, self1))

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop 4:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.outside_loop4
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.outside_loop4.body iter1 self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop body 5:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.outside_loop5.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Region)) (alloc.vec.Vec program.Region))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Region) v i
    let v1 := index_mut_back { r with stream := program.Use.Release }
    ok (cont (iter1, v1))

/-- [seed_engine::program::{seed_engine::program::Program}::outside]: loop 5:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.outside_loop5
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region) :
  Result (alloc.vec.Vec program.Region)
  := do
  loop
    (fun (iter1, v1) => program.Program.outside_loop5.body iter1 v1)
    (iter, v)

/-- [seed_engine::program::{seed_engine::program::Program}::outside]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.outside
  (self : program.Program) :
  Result (core.result.Result program.Plan Abort)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.plan.steps
  if b
  then
    let b1 ← alloc.vec.Vec.is_empty Global self.plan.lines
    if b1
    then
      let b2 ← alloc.vec.Vec.is_empty Global self.plan.ties
      let self1 ← program.Program.need self b2
      let b3 ← alloc.vec.Vec.is_empty Global self1.plan.numbers
      let b4 ← alloc.vec.Vec.is_empty Global self1.plan.factors
      let b5 ← alloc.vec.Vec.is_empty Global self1.plan.publics
      let self2 ← program.Program.need self1 ((b3 && b4) && b5)
      let self3 ← program.Program.need self2 (¬ self2.plan.run)
      let self4 ← program.Program.unmixed self3
      let self5 ← program.covering.Program.fit_covering self4
      let i := alloc.vec.Vec.len self5.plan.nodes
      let self6 ←
        program.Program.outside_loop0 { start := 0#usize, «end» := i } self5
      let i1 := alloc.vec.Vec.len self6.plan.regions
      let v ←
        program.Program.outside_loop1 { start := 0#usize, «end» := i1 }
          self6.plan.regions
      let self7 ←
        program.Program.place_regions
          { self6 with plan := { self6.plan with regions := v } }
      if self7.refused
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok self7.plan)
    else
      let self1 ← program.Program.need self false
      let b2 ← alloc.vec.Vec.is_empty Global self1.plan.numbers
      let b3 ← alloc.vec.Vec.is_empty Global self1.plan.factors
      let b4 ← alloc.vec.Vec.is_empty Global self1.plan.publics
      let self2 ← program.Program.need self1 ((b2 && b3) && b4)
      let self3 ← program.Program.need self2 (¬ self2.plan.run)
      let self4 ← program.Program.unmixed self3
      let self5 ← program.covering.Program.fit_covering self4
      let i := alloc.vec.Vec.len self5.plan.nodes
      let self6 ←
        program.Program.outside_loop2 { start := 0#usize, «end» := i } self5
      let i1 := alloc.vec.Vec.len self6.plan.regions
      let v ←
        program.Program.outside_loop3 { start := 0#usize, «end» := i1 }
          self6.plan.regions
      let self7 ←
        program.Program.place_regions
          { self6 with plan := { self6.plan with regions := v } }
      if self7.refused
      then ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Ok self7.plan)
  else
    let self1 ← program.Program.need self false
    let b1 ← alloc.vec.Vec.is_empty Global self1.plan.numbers
    let b2 ← alloc.vec.Vec.is_empty Global self1.plan.factors
    let b3 ← alloc.vec.Vec.is_empty Global self1.plan.publics
    let self2 ← program.Program.need self1 ((b1 && b2) && b3)
    let self3 ← program.Program.need self2 (¬ self2.plan.run)
    let self4 ← program.Program.unmixed self3
    let self5 ← program.covering.Program.fit_covering self4
    let i := alloc.vec.Vec.len self5.plan.nodes
    let self6 ←
      program.Program.outside_loop4 { start := 0#usize, «end» := i } self5
    let i1 := alloc.vec.Vec.len self6.plan.regions
    let v ←
      program.Program.outside_loop5 { start := 0#usize, «end» := i1 }
        self6.plan.regions
    let self7 ←
      program.Program.place_regions
        { self6 with plan := { self6.plan with regions := v } }
    if self7.refused
    then ok (core.result.Result.Err Abort.Order)
    else ok (core.result.Result.Ok self7.plan)

/-- [seed_engine::program::{seed_engine::program::Program}::masks_serve_once]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.masks_serve_once_loop0.body
  (nodes : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (lows : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lows)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        nodes i
    match n.op with
    | program.Op.Drawn _ _ => ok (cont (iter1, lows))
    | program.Op.Second _ _ => ok (cont (iter1, lows))
    | program.Op.Low w =>
      let (i1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
          lows w
      let i2 ← i1 + 1#i32
      let lows1 := index_mut_back i2
      ok (cont (iter1, lows1))
    | program.Op.Sum _ _ => ok (cont (iter1, lows))
    | program.Op.Given => ok (cont (iter1, lows))
    | program.Op.OfSet _ => ok (cont (iter1, lows))
    | program.Op.Shown => ok (cont (iter1, lows))
    | program.Op.Xor _ _ => ok (cont (iter1, lows))
    | program.Op.Not _ => ok (cont (iter1, lows))
    | program.Op.And _ _ => ok (cont (iter1, lows))
    | program.Op.Flip _ _ => ok (cont (iter1, lows))
    | program.Op.Concat _ => ok (cont (iter1, lows))
    | program.Op.Pick _ _ => ok (cont (iter1, lows))
    | program.Op.Zero => ok (cont (iter1, lows))

/-- [seed_engine::program::{seed_engine::program::Program}::masks_serve_once]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.masks_serve_once_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec program.Node)
  (lows : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, lows1) => program.Program.masks_serve_once_loop0.body nodes
      iter1 lows1)
    (iter, lows)

/-- [seed_engine::program::{seed_engine::program::Program}::masks_serve_once]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.masks_serve_once_loop1.body
  (nodes : alloc.vec.Vec program.Node) (steps : alloc.vec.Vec program.Step)
  (lows : alloc.vec.Vec Std.I32) (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec Bool) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × Bool) ((alloc.vec.Vec Bool) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, good))
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        steps i
    match s.mask with
    | none => ok (cont (iter1, masks, good))
    | some mask =>
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) nodes mask
      match n.op with
      | program.Op.Drawn _ _ => ok (cont (iter1, masks, good))
      | program.Op.Second _ _ => ok (cont (iter1, masks, good))
      | program.Op.Low w =>
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            masks w
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
            lows w
        let masks1 := index_mut_back true
        ok (cont (iter1, masks1, good && (i1 = 1#i32)))
      | program.Op.Sum _ _ => ok (cont (iter1, masks, good))
      | program.Op.Given => ok (cont (iter1, masks, good))
      | program.Op.OfSet _ => ok (cont (iter1, masks, good))
      | program.Op.Shown => ok (cont (iter1, masks, good))
      | program.Op.Xor _ _ => ok (cont (iter1, masks, good))
      | program.Op.Not _ => ok (cont (iter1, masks, good))
      | program.Op.And _ _ => ok (cont (iter1, masks, good))
      | program.Op.Flip _ _ => ok (cont (iter1, masks, good))
      | program.Op.Concat _ => ok (cont (iter1, masks, good))
      | program.Op.Pick _ _ => ok (cont (iter1, masks, good))
      | program.Op.Zero => ok (cont (iter1, masks, good))

/-- [seed_engine::program::{seed_engine::program::Program}::masks_serve_once]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.masks_serve_once_loop1
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec program.Node)
  (steps : alloc.vec.Vec program.Step) (lows : alloc.vec.Vec Std.I32)
  (masks : alloc.vec.Vec Bool) (good : Bool) :
  Result ((alloc.vec.Vec Bool) × Bool)
  := do
  loop
    (fun (iter1, masks1, good1) => program.Program.masks_serve_once_loop1.body
      nodes steps lows iter1 masks1 good1)
    (iter, masks, good)

/-- [seed_engine::program::{seed_engine::program::Program}::masks_serve_once]: loop body 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.masks_serve_once_loop2.body
  (lines : alloc.vec.Vec program.Line) (masks : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        lines i
    let b := core.option.Option.is_some l.public
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        lines i
    let b1 ← program.Form.squares l1.form
    let l2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        lines i
    let s := alloc.vec.Vec.deref masks
    let b2 ← program.Form.reads l2.form s
    ok (cont (iter1, good && ((b && b1) || (¬ b2))))

/-- [seed_engine::program::{seed_engine::program::Program}::masks_serve_once]: loop 2:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.masks_serve_once_loop2
  (iter : core.ops.range.Range Std.Usize) (lines : alloc.vec.Vec program.Line)
  (masks : alloc.vec.Vec Bool) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => program.Program.masks_serve_once_loop2.body lines
      masks iter1 good1)
    (iter, good)

/-- [seed_engine::program::{seed_engine::program::Program}::masks_serve_once]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.masks_serve_once
  (self : program.Program) : Result Bool := do
  let i := alloc.vec.Vec.len self.plan.nodes
  let lows ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i
  let i1 := alloc.vec.Vec.len self.plan.nodes
  let masks ← alloc.vec.from_elem core.clone.CloneBool false i1
  let i2 := alloc.vec.Vec.len self.plan.nodes
  let lows1 ←
    program.Program.masks_serve_once_loop0 { start := 0#usize, «end» := i2 }
      self.plan.nodes lows
  let i3 := alloc.vec.Vec.len self.plan.steps
  let (masks1, good) ←
    program.Program.masks_serve_once_loop1 { start := 0#usize, «end» := i3 }
      self.plan.nodes self.plan.steps lows1 masks true
  let i4 := alloc.vec.Vec.len self.plan.lines
  program.Program.masks_serve_once_loop2 { start := 0#usize, «end» := i4 }
    self.plan.lines masks1 good

/-- [seed_engine::program::{seed_engine::program::Program}::add_check]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_check_loop0.body
  (ring : program.Ring) (blocks : alloc.vec.Vec Std.Usize) (i : Std.U32)
  (weighed : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (levels : alloc.vec.Vec program.Place) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Place)) (program.Program × (alloc.vec.Vec
    program.Place)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, levels))
  | some l =>
    let i1 ← weighed + 1#usize
    let i2 ← i1 + l
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        blocks l
    let i4 ← 2#usize * i3
    let i5 ← i4 - 2#usize
    let («at», self1) ←
      program.Program.step self i2 program.Kind.Kept ring i5 i
    let (_, self2) ← program.Program.masked self1 «at» program.Family.All 0#u32
    let levels1 ← alloc.vec.Vec.push levels «at»
    ok (cont (iter1, self2, levels1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_check]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_check_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (blocks : alloc.vec.Vec Std.Usize) (i : Std.U32)
  (weighed : Std.Usize) (levels : alloc.vec.Vec program.Place) :
  Result (program.Program × (alloc.vec.Vec program.Place))
  := do
  loop
    (fun (iter1, self1, levels1) => program.Program.add_check_loop0.body ring
      blocks i weighed iter1 self1 levels1)
    (iter, self, levels)

/-- [seed_engine::program::{seed_engine::program::Program}::add_check]: loop body 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.add_check_loop1.body
  (ring : program.Ring) (targets : Std.Usize) (tested : Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) (further : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wire)) (program.Program × (alloc.vec.Vec
    program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, further))
  | some slot =>
    let i ← tested * targets
    let (w, self1) ←
      program.Program.apart self program.Use.Blind ring i slot (some first)
    let further1 ← alloc.vec.Vec.push further w
    ok (cont (iter1, self1, further1))

/-- [seed_engine::program::{seed_engine::program::Program}::add_check]: loop 1:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.add_check_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (ring : program.Ring) (targets : Std.Usize) (tested : Std.Usize)
  (first : Std.Usize) (further : alloc.vec.Vec program.Wire) :
  Result (program.Program × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, self1, further1) => program.Program.add_check_loop1.body ring
      targets tested first iter1 self1 further1)
    (iter, self, further)

/-- [seed_engine::program::{seed_engine::program::Program}::add_check]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.add_check
  (self : program.Program) (ring : program.Ring)
  (t : ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
  Std.Usize) × Bool)) (most : Std.Usize) :
  Result program.Program
  := do
  let (small1, whole, blocks, split) := t
  let i ← lift (self.plan.parties.preparers ||| self.plan.parties.outsiders)
  let i1 ← core.num.U32.count_ones i
  let targets ← lift (UScalar.cast .Usize i1)
  let i2 := alloc.vec.Vec.len blocks
  let (self1, levels) ←
    program.Program.add_check_loop0 { start := 0#usize, «end» := i2 } self ring
      blocks self.plan.parties.wide self.plan.weighed (alloc.vec.Vec.new
      program.Place)
  let s := alloc.vec.Vec.deref small1
  let v ← program.spread.Program.in_slot self1 s 0#usize
  let i3 := alloc.vec.Vec.len v
  let s1 := alloc.vec.Vec.deref whole
  let v1 ← program.spread.Program.in_slot self1 s1 0#usize
  let i4 := alloc.vec.Vec.len v1
  let here ← i3 + i4
  let b ← alloc.vec.Vec.is_empty Global blocks
  let i5 := alloc.vec.Vec.len small1
  let i6 := alloc.vec.Vec.len whole
  let i7 ← i5 + i6
  if (¬ b) && (here < i7)
  then
    let i8 ← self.plan.weighed + most
    let i9 ← i8 + 1#usize
    program.spread.Program.spread self1 ring t levels (self.plan.weighed, i9)
      targets
  else
    let b1 ← alloc.vec.Vec.is_empty Global blocks
    let (self2, last) ←
      if b1
      then ok (self1, none)
      else
        do
        let (mask, self3) ←
          program.Program.drawn self1 program.Use.Mask program.Family.All ring
            1#usize
        let i8 ← self.plan.weighed + most
        let i9 ← i8 + 1#usize
        let («at», self4) ←
          program.Program.step self3 i9 program.Kind.Open ring 1#usize
            self.plan.parties.narrow
        let i10 ← self.plan.weighed + most
        let i11 ← i10 + 1#usize
        let (p, self5) ← program.Program.shown self4 ring 1#usize i11 false
        let (s2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            program.Step) self5.plan.steps «at»
        let v2 := index_mut_back { s2 with «public» := (some p) }
        ok ({ self5 with plan := { self5.plan with steps := v2 } }, some (mask,
          «at»))
    let b2 ← alloc.vec.Vec.is_empty Global blocks
    let rows ←
      if b2
      then
        do
        let i8 := alloc.vec.Vec.len small1
        let i9 := alloc.vec.Vec.len whole
        let i10 ← i8 + i9
        ok (UScalar.cast_fromBool .Usize (i10 > 0#usize))
      else ok 2#usize
    let (tied, spread) ← program.Plan.linked self2.plan ring
    let i8 ← lift (UScalar.cast_fromBool .Usize tied)
    let tested ← rows + i8
    if tested > 0#usize
    then
      let i9 ← tested * targets
      let (blinds, self3) ←
        program.Program.drawn self2 program.Use.Blind program.Family.All ring
          i9
      let i10 := alloc.vec.Vec.len self3.plan.regions
      let first ← i10 - 1#usize
      let far : Bool ←
        if rows = 1#usize
        then
          do
          let b3 ←
            core.cmp.PartialEq.ne.trait_default
              program.Ring.Insts.CoreCmpPartialEqRing ring program.Ring.Six
          if b3
          then
            let b4 ←
              core.cmp.PartialEq.ne.trait_default
                program.Ring.Insts.CoreCmpPartialEqRing ring
                program.Ring.Large6
            if b4
            then ok true
            else ok spread
          else ok spread
        else ok spread
      let (t1, i11) ←
        if far
        then ok (self3.plan.terms, self3.plan.terms.slots)
        else ok (self3.plan.terms, 1#usize)
      let (self4, further) ←
        program.Program.add_check_loop1 { start := 1#usize, «end» := i11 }
          { self3 with plan := { self3.plan with terms := t1 } } ring targets
          tested first (alloc.vec.Vec.new program.Wire)
      let v2 ←
        alloc.vec.Vec.push self4.plan.folds
          ({
             ring,
             small := small1,
             whole,
             weighed := self.plan.weighed,
             blocks,
             levels,
             split,
             last,
             tested,
             blinds,
             further,
             by_slot := (alloc.vec.Vec.new program.Alone),
             alone := false
           } : program.Folds)
      ok { self4 with plan := { self4.plan with folds := v2 } }
    else ok self2

/-- [seed_engine::program::{seed_engine::program::Program}::fit_rounds]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.fit_rounds_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps i
    let self1 ← program.Program.need self (s.round < 65535#usize)
    ok (cont (iter1, self1))

/-- [seed_engine::program::{seed_engine::program::Program}::fit_rounds]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.fit_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.fit_rounds_loop.body iter1 self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::fit_rounds]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.fit_rounds
  (self : program.Program) : Result program.Program := do
  let i := alloc.vec.Vec.len self.plan.steps
  program.Program.fit_rounds_loop { start := 0#usize, «end» := i } self

/-- [seed_engine::program::{seed_engine::program::Program}::fit_ring]: loop body 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop_body]
def _root_.seed_engine.program.Program.fit_ring_loop.body
  (named : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        self.plan.lines i
    let bits ←
      match l.ring with
      | program.Ring.Bit => ok 0#usize
      | program.Ring.Residue => ok 0#usize
      | program.Ring.K => ok 0#usize
      | program.Ring.F => ok 0#usize
      | program.Ring.Z n => ok n
      | program.Ring.L _ => ok 0#usize
      | program.Ring.P => ok 0#usize
      | program.Ring.Six => ok 0#usize
      | program.Ring.Short => ok 0#usize
      | program.Ring.P26 => ok 0#usize
      | program.Ring.Large => ok 0#usize
      | program.Ring.Large6 => ok 0#usize
    let self1 ← program.Program.need self (bits <= named)
    ok (cont (iter1, self1))

/-- [seed_engine::program::{seed_engine::program::Program}::fit_ring]: loop 0:
    Source: 'seed-engine/src/program.rs' -/
@[rust_loop]
def _root_.seed_engine.program.Program.fit_ring_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (named : Std.Usize) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.fit_ring_loop.body named iter1
      self1)
    (iter, self)

/-- [seed_engine::program::{seed_engine::program::Program}::fit_ring]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Program.fit_ring
  (self : program.Program) (named : Std.Usize) : Result program.Program := do
  let i := alloc.vec.Vec.len self.plan.lines
  program.Program.fit_ring_loop { start := 0#usize, «end» := i } self named

end seed_engine
