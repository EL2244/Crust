-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeFolds
import Rust.SeedEngineDispute.Funs.FirmDisputeRows
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::answer::{impl core::clone::Clone for seed_engine::firm::dispute::answer::Own<'a, T>}::clone]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.Insts.CoreCloneClone.clone
  {T : Type} (corecloneCloneInst : core.clone.Clone T)
  (self : firm.dispute.answer.Own T) :
  Result (firm.dispute.answer.Own T)
  := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.me)
  let a ← core.clone.impls.CloneShared.clone self.setup
  let c ← core.clone.impls.CloneShared.clone self.crew
  let r ← core.clone.impls.CloneShared.clone self.replay
  let t ← core.clone.impls.CloneShared.clone self.word
  let s ← core.clone.impls.CloneShared.clone self.gap
  ok { me := i, setup := a, crew := c, replay := r, word := t, gap := s }

/-- Trait implementation: [seed_engine::firm::dispute::answer::{impl core::clone::Clone for seed_engine::firm::dispute::answer::Own<'a, T>}]
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.answer.Own.Insts.CoreCloneClone {T : Type} (corecloneCloneInst
  : core.clone.Clone T) : core.clone.Clone (firm.dispute.answer.Own T) := {
  clone := firm.dispute.answer.Own.Insts.CoreCloneClone.clone
    corecloneCloneInst
}

/-- Trait implementation: [seed_engine::firm::dispute::answer::{impl core::marker::Copy for seed_engine::firm::dispute::answer::Own<'a, T>}]
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.answer.Own.Insts.CoreMarkerCopy {T : Type} (coremarkerCopyInst
  : core.marker.Copy T) : core.marker.Copy (firm.dispute.answer.Own T) := {
  cloneInst := firm.dispute.answer.Own.Insts.CoreCloneClone
    coremarkerCopyInst.cloneInst
}

/-- [seed_engine::firm::dispute::answer::shown]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.shown
  (cache : firm.dispute.sums.Cache) (line : program.Line) :
  Result (Option (program.Wire × program.Public))
  := do
  match line.wire with
  | none => ok none
  | some w =>
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (program.Wire × program.Public))) cache.shown w

/-- [seed_engine::firm::dispute::answer::term]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.term
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (p : (firm.dispute.sums.View × firm.dispute.sums.Cache))
  (p1 : (Std.Usize × Std.Usize)) (r : firm.dispute.rows.Reads)
  (claims : Slice (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  let (v, cache) := p
  let (line, lane) := p1
  let r1 ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r1
  let line1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      v.plan.lines line
  let out ← firm.dispute.rows.parts fieldWholeInst v.plan.terms line1 r claims
  let o ← firm.dispute.answer.shown cache line1
  match o with
  | none => ok out
  | some p2 =>
    let (_, p3) := p2
    let d ← store.Store.public v.store p3
    let reply ←
      firm.dispute.sums.Value.of fieldWholeInst base line1.ring d line1.count
        lane
    let s ← lift (core.option.Option.unwrap_or line1.slot 0#usize)
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out s
    let v2 ←
      firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
        fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
    let v3 ← firm.dispute.sums.Value.minus fieldWholeInst v2 base reply
    let v4 ← firm.dispute.sums.Value.minus fieldWholeInst v1 base v3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) out s
    ok (index_mut_back v4)

/-- [seed_engine::firm::dispute::answer::points]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.points_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache)
  (v : alloc.vec.Vec (program.Wire × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Value T))) (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize)) v k1
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize)) v k1
    let v1 ←
      firm.dispute.sums.point fieldWholeInst
        { plan := p, store := s, rid := a, views := s1, without := i } cache w
        i1
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::points]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.points_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache)
  (v : alloc.vec.Vec (program.Wire × Std.Usize))
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.points_loop.body fieldWholeInst p
      s a s1 i cache v iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::points]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.points
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (r : firm.dispute.rows.Reads) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  let i := alloc.vec.Vec.len r.lanes
  let out := alloc.vec.Vec.with_capacity (firm.dispute.sums.Value T) i
  let i1 := alloc.vec.Vec.len r.lanes
  firm.dispute.answer.points_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } v.plan v.store v.rid v.views v.without
    cache r.lanes out

/-- [seed_engine::firm::dispute::answer::label]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.label
  (v : firm.dispute.sums.View) (setup1 : Array Std.U8 64#usize)
  (place : Std.Usize) :
  Result firm.pads.Label
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      v.plan.steps place
  let i ← step.round - 1#usize
  let a ← Slice.index_usize v.views i
  let c ← program.firm.class step.ring
  ok { setup := setup1, round := step.round, view := a, «class» := c }

/-- [seed_engine::firm::dispute::answer::padded]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.padded
  (plan : program.Plan) (place : Std.Usize) (lane : Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len plan.steps
  if place < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps place
    if lane < s.count
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps place
      match s1.kind with
      | program.Kind.Input _ => ok false
      | program.Kind.Note _ => ok false
      | program.Kind.Kept => ok true
      | program.Kind.Open => ok true
      | program.Kind.Loose _ => ok false
      | program.Kind.Sum => ok true
      | program.Kind.Cut _ => ok false
    else ok false
  else ok false

/-- [seed_engine::firm::dispute::answer::put_all]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.put_all_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize x i
    let out1 ← fieldWholeInst.put t out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::put_all]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.put_all_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.put_all_loop.body fieldWholeInst
      x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::put_all]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.put_all
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : Slice T)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  firm.dispute.answer.put_all_loop fieldWholeInst
    { start := 0#usize, «end» := i } x out

/-- [seed_engine::firm::dispute::answer::or_zero]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.or_zero
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : Slice T)
  (s : Std.Usize) :
  Result T
  := do
  let i := Slice.len x
  if s < i
  then Slice.index_usize x s
  else
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default

/-- [seed_engine::firm::dispute::answer::blinded]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.blinded
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (store1 : store.Store) (blinds : Slice (Option program.Wire)) (s : Std.Usize)
  (weight : T) :
  Result T
  := do
  let i := Slice.len blinds
  let blind ← if s < i
              then Slice.index_usize blinds s
              else ok none
  match blind with
  | none =>
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  | some b =>
    let d ← store.Store.point store1 b
    let s1 ← fieldWholeInst.checkBigInst.WholeInst.of d
    let t ← Slice.index_usize s1 0#usize
    fieldWholeInst.checkBigInst.WholeInst.times weight t

/-- [seed_engine::firm::dispute::answer::form]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.form
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (a : Array Std.Usize 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let slot ← Array.index_usize a 0#usize
  let place ← Array.index_usize a 2#usize
  let «at» ← Array.index_usize a 3#usize
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      Std.Usize)) cache.lines place
  match o with
  | none => ok (false, out)
  | some line =>
    let r ← fieldWholeInst.RING
    let base ← firm.dispute.field.Base.of v.plan.terms r
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v.plan.lines line
    let r1 ← firm.dispute.rows.reads v.plan l «at»
    let v1 ← firm.dispute.answer.points fieldWholeInst v cache r1
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      firm.dispute.answer.term fieldWholeInst (v, cache) (line, «at») r1 s
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v2 slot
    let out1 ← firm.dispute.field.Base.put base v3.small out
    ok (true, out1)

/-- [seed_engine::firm::dispute::answer::forms]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.forms_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache) (all : Slice (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (true, out))
  | some k1 =>
    let a1 ← Slice.index_usize all k1
    let (b, out1) ←
      firm.dispute.answer.form fieldWholeInst
        { plan := p, store := s, rid := a, views := s1, without := i } cache a1
        out
    if b
    then ok (cont (iter1, out1))
    else ok (done (false, out1))

/-- [seed_engine::firm::dispute::answer::forms]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.forms_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache)
  (all : Slice (Array Std.Usize 4#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.forms_loop.body fieldWholeInst p
      s a s1 i cache all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::forms]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.forms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (all : Slice (Array Std.Usize 4#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len all
  firm.dispute.answer.forms_loop fieldWholeInst
    { start := 0#usize, «end» := i } v.plan v.store v.rid v.views v.without
    cache all out

/-- [seed_engine::firm::dispute::answer::blind]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.blind_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (store1 : store.Store) (blinds : Slice (Option program.Wire))
  (iter : core.ops.range.Range Std.Usize) (weights : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some s =>
    let t ← Slice.index_usize weights s
    let t1 ← firm.dispute.answer.blinded fieldWholeInst store1 blinds s t
    let s1 ← Slice.update weights s t1
    ok (cont (iter1, s1))

/-- [seed_engine::firm::dispute::answer::blind]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.blind_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (blinds : Slice (Option program.Wire)) (weights : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, weights1) => firm.dispute.answer.blind_loop.body
      fieldWholeInst store1 blinds iter1 weights1)
    (iter, weights)

/-- [seed_engine::firm::dispute::answer::blind]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.blind
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (store1 : store.Store) (blinds : Slice (Option program.Wire))
  (weights : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len weights
  firm.dispute.answer.blind_loop fieldWholeInst
    { start := 0#usize, «end» := i } store1 blinds weights

/-- [seed_engine::firm::dispute::answer::spots]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.spots_loop.body
  (plan : program.Plan)
  (carrier : ((alloc.vec.Vec program.firm.Load) × Std.Usize × Std.Usize))
  (lane : Std.Usize) (sets : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.dispute.asks.Spot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.dispute.asks.Spot)) (alloc.vec.Vec firm.dispute.asks.Spot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← Slice.index_usize sets k1
    let s ← firm.dispute.asks.Spot.of plan carrier lane i
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::spots]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.spots_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (carrier : ((alloc.vec.Vec program.firm.Load) × Std.Usize × Std.Usize))
  (lane : Std.Usize) (sets : Slice Std.U32)
  (out : alloc.vec.Vec firm.dispute.asks.Spot) :
  Result (alloc.vec.Vec firm.dispute.asks.Spot)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.spots_loop.body plan carrier lane
      sets iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::spots]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.spots
  (plan : program.Plan)
  (carrier : ((alloc.vec.Vec program.firm.Load) × Std.Usize × Std.Usize))
  (lane : Std.Usize) (sets : Slice Std.U32) :
  Result (alloc.vec.Vec firm.dispute.asks.Spot)
  := do
  let i := Slice.len sets
  firm.dispute.answer.spots_loop { start := 0#usize, «end» := i } plan carrier
    lane sets (alloc.vec.Vec.new firm.dispute.asks.Spot)

/-- [seed_engine::firm::dispute::answer::within]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.within
  (before : Slice Std.Usize) (k1 : Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← Slice.index_usize before k1
  let i1 ← if «from» > i
           then ok «from»
           else Slice.index_usize before k1
  let i2 ← k1 + 1#usize
  let i3 ← Slice.index_usize before i2
  if «to» < i3
  then ok (i1, «to»)
  else let i4 ← k1 + 1#usize
       let to1 ← Slice.index_usize before i4
       ok (i1, to1)

/-- [seed_engine::firm::dispute::answer::weigh]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.weigh_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (weights : Slice T) (pads1 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let t ← Slice.index_usize weights i
    let i1 ← Slice.index_usize pads1 i
    let a ← firm.dispute.field.pt i1
    let t1 ← fieldWholeInst.small base a
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t t1
    let sum1 ← fieldWholeInst.checkBigInst.WholeInst.plus sum t2
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::dispute::answer::weigh]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.weigh_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (weights : Slice T) (pads1 : Slice Std.U32) (sum : T) :
  Result T
  := do
  loop
    (fun (iter1, sum1) => firm.dispute.answer.weigh_loop.body fieldWholeInst
      base weights pads1 iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::dispute::answer::weigh]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.weigh
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (weights : Slice T) (pads1 : Slice Std.U32)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result T
  := do
  let sum ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  firm.dispute.answer.weigh_loop fieldWholeInst
    { start := «from», «end» := «to» } base weights pads1 sum

/-- [seed_engine::firm::dispute::answer::tie_sum]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.tie_sum
  (parts : Slice (Std.Usize × Std.Usize)) (k1 : Std.Usize) :
  Result (Array Std.Usize 3#usize)
  := do
  let i := Slice.len parts
  if k1 < i
  then
    let (i1, _) ← Slice.index_usize parts k1
    let (_, i2) ← Slice.index_usize parts k1
    ok (Array.make 3#usize [ firm.dispute.asks.GAP, i1, i2 ])
  else
    let i1 := Slice.len parts
    let i2 ← k1 - i1
    ok (Array.make 3#usize [ firm.dispute.asks.MU, i2, 0#usize ])

/-- [seed_engine::firm::dispute::answer::whole_sum]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.whole_sum
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (held : H)
  («public» : firm.dispute.asks.Public T) (of : Array Std.Usize 3#usize) :
  Result ((Option T) × firm.dispute.sums.Cache × (firm.dispute.asks.Public T))
  := do
  let (o, public1, cache1) ←
    firm.dispute.asks.Public.sum fieldWholeInst HeldInst.OuterInst «public» v
      cache held of
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← firm.dispute.sums.Sum.len fieldWholeInst val
    let o1 ←
      firm.dispute.sums.Sum.part fieldWholeInst HeldInst val v cache1 held
        0#usize i
    ok (o1, cache1, public1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        T residual
    ok (o1, cache1, public1)

/-- [seed_engine::firm::dispute::answer::tie_parts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.tie_parts_loop.body
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (held : H) (parts : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (cache : firm.dispute.sums.Cache)
  («public» : firm.dispute.asks.Public T) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.sums.Cache × (firm.dispute.asks.Public T) × (alloc.vec.Vec
    Std.U8)) (Bool × firm.dispute.sums.Cache × (firm.dispute.asks.Public T) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (true, cache, «public», out))
  | some k1 =>
    let s2 := alloc.vec.Vec.deref parts
    let a1 ← firm.dispute.answer.tie_sum s2 k1
    let (o1, cache1, public1) ←
      firm.dispute.answer.whole_sum fieldWholeInst HeldInst
        { plan := p, store := s, rid := a, views := s1, without := i } cache
        held «public» a1
    match o1 with
    | none => ok (done (false, cache1, public1, out))
    | some x =>
      let out1 ← fieldWholeInst.put x out
      ok (cont (iter1, cache1, public1, out1))

/-- [seed_engine::firm::dispute::answer::tie_parts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.tie_parts_loop
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (iter : core.ops.range.Range Std.Usize)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache) (held : H)
  («public» : firm.dispute.asks.Public T) (out : alloc.vec.Vec Std.U8)
  (parts : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (Bool × firm.dispute.sums.Cache × (firm.dispute.asks.Public T) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, cache1, public1, out1) =>
      firm.dispute.answer.tie_parts_loop.body fieldWholeInst HeldInst p s a s1
      i held parts iter1 cache1 public1 out1)
    (iter, cache, «public», out)

/-- [seed_engine::firm::dispute::answer::tie_parts]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.tie_parts
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (held : H)
  («public» : firm.dispute.asks.Public T) (out : alloc.vec.Vec Std.U8) :
  Result (Bool × firm.dispute.sums.Cache × (firm.dispute.asks.Public T) ×
    (alloc.vec.Vec Std.U8))
  := do
  let parts ← firm.dispute.asks.gaps fieldWholeInst v.plan
  let i := alloc.vec.Vec.len parts
  let r ← fieldWholeInst.RING
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq r program.Ring.F
  let i1 ←
    if b
    then do
         let s ← firm.dispute.asks.summed v.plan
         ok (Slice.len s)
    else ok 0#usize
  let count ← i + i1
  firm.dispute.answer.tie_parts_loop fieldWholeInst HeldInst
    { start := 0#usize, «end» := count } v.plan v.store v.rid v.views 
    v.without cache held «public» out parts

/-- [seed_engine::firm::dispute::answer::lane]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.lane
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (held : H) («at» : firm.dispute.Read)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  match «at» with
  | firm.dispute.Read.Lane w l =>
    let v1 ← firm.dispute.sums.point fieldWholeInst v cache w l
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v.plan.nodes w
    let b ← program.Ring.whole n.ring
    let out1 ← firm.dispute.sums.Value.put fieldWholeInst v1 base b out
    ok (true, out1)
  | firm.dispute.Read.Carried n =>
    let r1 ← fieldWholeInst.SMALL
    let o ← firm.dispute.sums.carried HeldInst held r1 n
    match o with
    | none => ok (false, out)
    | some x =>
      let out1 ← firm.dispute.field.Base.put base x out
      ok (true, out1)

/-- [seed_engine::firm::dispute::answer::lanes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.lanes_loop.body
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache) (held : H)
  (sum : firm.dispute.sums.Sum T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (Option (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i1 =>
    let (r, _) ← firm.dispute.sums.Sum.term fieldWholeInst sum i1
    let (b, out1) ←
      firm.dispute.answer.lane fieldWholeInst HeldInst
        { plan := p, store := s, rid := a, views := s1, without := i } cache
        held r out
    if b
    then ok (cont (iter1, out1))
    else ok (done none)

/-- [seed_engine::firm::dispute::answer::lanes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.lanes_loop
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (iter : core.ops.range.Range Std.Usize)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache) (held : H) (sum : firm.dispute.sums.Sum T)
  (out : alloc.vec.Vec Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.lanes_loop.body fieldWholeInst
      HeldInst p s a s1 i cache held sum iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::lanes]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.lanes
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (held : H) (sum : firm.dispute.sums.Sum T)
  (p : (Std.Usize × Std.Usize)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let («from», «to») := p
  firm.dispute.answer.lanes_loop fieldWholeInst HeldInst
    { start := «from», «end» := «to» } v.plan v.store v.rid v.views v.without
    cache held sum (alloc.vec.Vec.new Std.U8)

/-- [seed_engine::firm::dispute::answer::parts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.parts_loop.body
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache) (held : H)
  (sum : firm.dispute.sums.Sum T) (ends : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (Option (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some k1 =>
    let i1 ← Slice.index_usize ends k1
    let i2 ← k1 + 1#usize
    let i3 ← Slice.index_usize ends i2
    let o1 ←
      firm.dispute.sums.Sum.part fieldWholeInst HeldInst sum
        { plan := p, store := s, rid := a, views := s1, without := i } cache
        held i1 i3
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← fieldWholeInst.put val out
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
      ok (done o2)

/-- [seed_engine::firm::dispute::answer::parts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.parts_loop
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (iter : core.ops.range.Range Std.Usize)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache) (held : H) (sum : firm.dispute.sums.Sum T)
  (ends : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.parts_loop.body fieldWholeInst
      HeldInst p s a s1 i cache held sum ends iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::parts]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.parts
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (held : H) (sum : firm.dispute.sums.Sum T)
  (ends : Slice Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len ends
  let i1 ← i - 1#usize
  firm.dispute.answer.parts_loop fieldWholeInst HeldInst
    { start := 0#usize, «end» := i1 } v.plan v.store v.rid v.views v.without
    cache held sum ends (alloc.vec.Vec.new Std.U8)

/-- [seed_engine::firm::dispute::answer::cut]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.cut
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (held : H)
  («public» : firm.dispute.asks.Public T) (a : Array Std.Usize 5#usize) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.dispute.sums.Cache ×
    (firm.dispute.asks.Public T))
  := do
  let a1 ← Array.index_usize a 0#usize
  let b ← Array.index_usize a 1#usize
  let c ← Array.index_usize a 2#usize
  let d ← Array.index_usize a 3#usize
  let e ← Array.index_usize a 4#usize
  let (o, public1, cache1) ←
    firm.dispute.asks.Public.sum fieldWholeInst HeldInst.OuterInst «public» v
      cache held (Array.make 3#usize [ a1, b, c ])
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if d >= e
    then ok (none, cache1, public1)
    else
      let i ← firm.dispute.sums.Sum.len fieldWholeInst val
      if e > i
      then ok (none, cache1, public1)
      else
        let i1 ← e - d
        if i1 > firm.dispute.asks.PARTS
        then
          let v1 ← firm.dispute.asks.cuts d e
          let s := alloc.vec.Vec.deref v1
          let o1 ←
            firm.dispute.answer.parts fieldWholeInst HeldInst v cache1 held val
              s
          ok (o1, cache1, public1)
        else
          let o1 ←
            firm.dispute.answer.lanes fieldWholeInst HeldInst v cache1 held val
              (d, e)
          ok (o1, cache1, public1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
    ok (o1, cache1, public1)

/-- [seed_engine::firm::dispute::answer::row]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.row_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (line : program.Line) (base : firm.dispute.field.Base)
  (claims : alloc.vec.Vec (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) claims k1
    let b ← program.Ring.whole line.ring
    let out1 ← firm.dispute.sums.Value.put fieldWholeInst v base b out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::row]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.row_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (line : program.Line)
  (base : firm.dispute.field.Base) (out : alloc.vec.Vec Std.U8)
  (claims : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.row_loop.body fieldWholeInst line
      base claims iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::row]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.row
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (line : program.Line) (lane : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  let r1 ← firm.dispute.rows.reads v.plan line lane
  let claims ← firm.dispute.answer.points fieldWholeInst v cache r1
  let i := alloc.vec.Vec.len claims
  firm.dispute.answer.row_loop fieldWholeInst { start := 0#usize, «end» := i }
    line base (alloc.vec.Vec.new Std.U8) claims

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::on_rows]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.on_rows_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (r : check.trace.Replay) (store1 : store.Store)
  (v : alloc.vec.Vec program.Place) (v1 : alloc.vec.Vec (Option program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        program.Wire)) v1 s
    match o1 with
    | none => ok (cont (iter1, out))
    | some b =>
      let d ← store.Store.point store1 b
      let s1 ← fieldWholeInst.checkBigInst.WholeInst.of d
      let t ← Slice.index_usize s1 0#usize
      let out1 ← fieldWholeInst.put t out
      let b1 ← alloc.vec.Vec.is_empty Global v
      if b1
      then ok (cont (iter1, out1))
      else
        let s2 ← fieldWholeInst.checkBigInst.WholeInst.of r.rows
        let t1 ← Slice.index_usize s2 s
        let out2 ← fieldWholeInst.put t1 out1
        ok (cont (iter1, out2))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::on_rows]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.on_rows_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (r : check.trace.Replay)
  (store1 : store.Store) (v : alloc.vec.Vec program.Place)
  (v1 : alloc.vec.Vec (Option program.Wire)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.on_rows_loop.body
      fieldWholeInst r store1 v v1 iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::on_rows]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.on_rows
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (store1 : store.Store)
  (test : program.firm.Test) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len test.rows
  firm.dispute.answer.Own.on_rows_loop fieldWholeInst
    { start := 0#usize, «end» := i } self.replay store1 test.levels test.rows
    out

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::start]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.start_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (d : store.Data)
  (store1 : store.Store) (v : alloc.vec.Vec program.firm.Last)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← fieldWholeInst.checkBigInst.WholeInst.of d
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let t ← Slice.index_usize s l.slot
    let out1 ← fieldWholeInst.put t out
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let d1 ← store.Store.point store1 l1.blind
    let s1 ← fieldWholeInst.checkBigInst.WholeInst.of d1
    let t1 ← Slice.index_usize s1 0#usize
    let out2 ← fieldWholeInst.put t1 out1
    ok (cont (iter1, out2))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::start]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.start_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (d : store.Data)
  (store1 : store.Store) (v : alloc.vec.Vec program.firm.Last)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.start_loop0.body
      fieldWholeInst d store1 v iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::start]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.start_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (s : Slice T)
  (store1 : store.Store) (v : alloc.vec.Vec (Option program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s1 =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        program.Wire)) v s1
    match o1 with
    | none => ok (cont (iter1, out))
    | some b =>
      let d ← store.Store.point store1 b
      let s2 ← fieldWholeInst.checkBigInst.WholeInst.of d
      let t ← Slice.index_usize s2 0#usize
      let out1 ← fieldWholeInst.put t out
      let t1 ← firm.dispute.answer.or_zero fieldWholeInst s s1
      let out2 ← fieldWholeInst.put t1 out1
      ok (cont (iter1, out2))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::start]: loop 1:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.start_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (s : Slice T) (store1 : store.Store)
  (v : alloc.vec.Vec (Option program.Wire)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.start_loop1.body
      fieldWholeInst s store1 v iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::start]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.start
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (store1 : store.Store)
  (test : program.firm.Test) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← fieldWholeInst.put self.word (alloc.vec.Vec.new Std.U8)
  let s ← fieldWholeInst.checkBigInst.WholeInst.of self.replay.terms
  let out1 ← firm.dispute.answer.put_all fieldWholeInst s out
  let i := alloc.vec.Vec.len test.lasts
  let out2 ←
    firm.dispute.answer.Own.start_loop0 fieldWholeInst
      { start := 0#usize, «end» := i } self.replay.x store1 test.lasts out1
  let out3 ←
    firm.dispute.answer.Own.on_rows fieldWholeInst self store1 test out2
  let i1 := alloc.vec.Vec.len test.gap
  firm.dispute.answer.Own.start_loop1 fieldWholeInst
    { start := 0#usize, «end» := i1 } self.gap store1 test.gap out3

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::factors]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.factors
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (test : program.firm.Test) :
  Result (alloc.vec.Vec T)
  := do
  let out ←
    firm.dispute.field.at_slots fieldWholeInst v.plan.terms
      v.plan.parties.preparers self.me
  let b ← alloc.vec.Vec.is_empty Global test.levels
  if b
  then
    let s := alloc.vec.Vec.deref test.rows
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ← firm.dispute.answer.blind fieldWholeInst v.store s s1
    ok (deref_mut_back s2)
  else ok out

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::level]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.level_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (r : check.trace.Replay) (i : Std.U64) (o : Option program.Wire)
  (l : Std.Usize) (weight : T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (cache : firm.dispute.sums.Cache) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some m =>
    let out1 ←
      match o with
      | none => ok out
      | some mask =>
        do
        let v ←
          firm.dispute.sums.point fieldWholeInst
            { plan := p, store := s, rid := a, views := s1, without := i }
            cache mask m
        fieldWholeInst.put v.whole out
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        r.levels l
    let s2 ← fieldWholeInst.checkBigInst.WholeInst.of d
    let t ← Slice.index_usize s2 m
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times t weight
    let out2 ← fieldWholeInst.put t1 out1
    ok (cont (iter1, out2))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::level]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.level_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (r : check.trace.Replay)
  (i : Std.U64) (o : Option program.Wire) (l : Std.Usize) (weight : T)
  (out : alloc.vec.Vec Std.U8) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (cache : firm.dispute.sums.Cache) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.level_loop.body
      fieldWholeInst r i o l weight p s a s1 cache iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::level]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.level
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T)
  (p : (firm.dispute.sums.View × firm.dispute.sums.Cache))
  (step : program.Step) (l : Std.Usize) (weight : T)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (v, cache) := p
  firm.dispute.answer.Own.level_loop fieldWholeInst
    { start := 0#usize, «end» := step.count } self.replay v.without step.mask l
    weight out v.plan v.store v.rid v.views cache

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::nodes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.nodes_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (c : firm.crew.Crew) (r : check.trace.Replay)
  (t : T) (s : Slice T) (i1 : Std.U64) (levels : Slice program.Place)
  (weight : T) (p : program.Plan) (s1 : store.Store)
  (a1 : Array Std.U8 64#usize) (s2 : Slice (Array Std.U8 64#usize))
  (cache : firm.dispute.sums.Cache) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let p1 ← Slice.index_usize levels l
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        p.steps p1
    let out1 ←
      firm.dispute.answer.Own.level fieldWholeInst
        { me := i, setup := a, crew := c, replay := r, word := t, gap := s }
        ({ plan := p, store := s1, rid := a1, views := s2, without := i1 },
        cache) s3 l weight out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::nodes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.nodes_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (c : firm.crew.Crew) (r : check.trace.Replay)
  (t : T) (s : Slice T) (i1 : Std.U64) (levels : Slice program.Place)
  (weight : T) (out : alloc.vec.Vec Std.U8) (p : program.Plan)
  (s1 : store.Store) (a1 : Array Std.U8 64#usize)
  (s2 : Slice (Array Std.U8 64#usize)) (cache : firm.dispute.sums.Cache) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.nodes_loop.body
      fieldWholeInst i a c r t s i1 levels weight p s1 a1 s2 cache iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::nodes]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.nodes
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T)
  (p : (firm.dispute.sums.View × firm.dispute.sums.Cache))
  (levels : Slice program.Place) (weight : T) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (v, cache) := p
  let i := Slice.len levels
  firm.dispute.answer.Own.nodes_loop fieldWholeInst
    { start := 0#usize, «end» := i } self.me self.setup self.crew self.replay
    self.word self.gap v.without levels weight out v.plan v.store v.rid 
    v.views cache

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::levels]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.levels_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (r : check.trace.Replay) (v : alloc.vec.Vec program.firm.Last)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (check.trace.Replay × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, out))
  | some i =>
    let s ← fieldWholeInst.checkBigInst.WholeInst.of r.y
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let t ← Slice.index_usize s l.slot
    let out1 ← fieldWholeInst.put t out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::levels]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.levels_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (r : check.trace.Replay)
  (v : alloc.vec.Vec program.firm.Last) (out : alloc.vec.Vec Std.U8) :
  Result (check.trace.Replay × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.levels_loop.body
      fieldWholeInst r v iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::levels]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.levels
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) («public» : firm.dispute.asks.Public T) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← firm.dispute.asks.tests v.plan
  let test ← Slice.index_usize s «public».test
  let factors ← firm.dispute.answer.Own.factors fieldWholeInst self v test
  let i := alloc.vec.Vec.len test.lasts
  let (r, out) ←
    firm.dispute.answer.Own.levels_loop fieldWholeInst
      { start := 0#usize, «end» := i } self.replay test.lasts
      (alloc.vec.Vec.new Std.U8)
  let s1 ← fieldWholeInst.checkBigInst.WholeInst.of r.first
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) s1 { «end» := v.plan.terms.slots }
  let out1 ← firm.dispute.answer.put_all fieldWholeInst s2 out
  let i1 ← firm.dispute.rows.Rows.len fieldWholeInst «public».rows
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, i1 ]))
  let s4 := alloc.vec.Vec.deref factors
  let v1 ← firm.dispute.rows.Rows.terms fieldWholeInst «public».rows v s3 s4
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v1 0#usize
  let out2 ← fieldWholeInst.put t out1
  let s5 := alloc.vec.Vec.deref test.levels
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) factors
      0#usize
  firm.dispute.answer.Own.nodes fieldWholeInst { self with replay := r } (v,
    cache) s5 t1 out2

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::keys]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.keys_loop.body
  (i : Std.Usize) (c : firm.crew.Crew) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (sets : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Array Std.U8
    32#usize)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys1, sets))
  | some k1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) c.pairs i1
    let keys2 ← alloc.vec.Vec.push keys1 a
    let i2 ← 1#u32 <<< i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k1
    let i4 ← 1#u32 <<< i3
    let i5 ← lift (i2 ||| i4)
    let sets1 ← alloc.vec.Vec.push sets i5
    ok (cont (iter1, keys2, sets1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::keys]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.keys_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (c : firm.crew.Crew)
  (others : alloc.vec.Vec Std.Usize)
  (keys1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (sets : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, keys2, sets1) => firm.dispute.answer.Own.keys_loop.body i c
      others iter1 keys2 sets1)
    (iter, keys1, sets)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::keys]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.keys
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (load : program.firm.Load) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U32))
  := do
  let b ← firm.dispute.asks.packed load
  if b
  then
    let v ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
        core.clone.CloneU8) self.crew.covers
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.crew.sets
    ok (v, v1)
  else
    let i ← 1#u32 <<< self.me
    let i1 ← lift (~~~ i)
    let i2 ← lift (load.senders &&& i1)
    let others ← program.members i2
    let keys1 := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) 32#usize
    let i3 := alloc.vec.Vec.len others
    firm.dispute.answer.Own.keys_loop { start := 0#usize, «end» := i3 } 
      self.me self.crew others keys1 (alloc.vec.Vec.new Std.U32)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pads]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.pads_loop0.body
  (p : program.Plan) (lane : Std.Usize) (v : alloc.vec.Vec program.firm.Load)
  (i : Std.Usize) (i1 : Std.Usize)
  (keys1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (sets : alloc.vec.Vec Std.U32) (label : firm.pads.Label)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let «from» ← lanes.LANES * first
    let i2 := alloc.vec.Vec.len sets
    let i3 ← «from» + lanes.LANES
    let «to» ←
      if i2 < i3
      then ok (alloc.vec.Vec.len sets)
      else «from» + lanes.LANES
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        sets { start := «from», «end» := «to» }
    let spots ← firm.dispute.answer.spots p (v, i, i1) lane s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 32#usize)) keys1 { start := «from», «end» := «to» }
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        sets { start := «from», «end» := «to» }
    let s3 := alloc.vec.Vec.deref spots
    let out1 ← firm.dispute.asks.values label s1 s2 s3 out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pads]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.pads_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (lane : Std.Usize)
  (v : alloc.vec.Vec program.firm.Load) (i : Std.Usize) (i1 : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (keys1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (sets : alloc.vec.Vec Std.U32) (label : firm.pads.Label) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.pads_loop0.body p lane v i i1
      keys1 sets label iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pads]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.pads_loop1.body
  (p : program.Plan) (lane : Std.Usize) (v : alloc.vec.Vec program.firm.Load)
  (i : Std.Usize) (i1 : Std.Usize)
  (keys1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (sets : alloc.vec.Vec Std.U32) (label : firm.pads.Label)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let «from» ← lanes.LANES * first
    let i2 := alloc.vec.Vec.len sets
    let i3 ← «from» + lanes.LANES
    let «to» ←
      if i2 < i3
      then ok (alloc.vec.Vec.len sets)
      else «from» + lanes.LANES
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        sets { start := «from», «end» := «to» }
    let spots ← firm.dispute.answer.spots p (v, i, i1) lane s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 32#usize)) keys1 { start := «from», «end» := «to» }
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        sets { start := «from», «end» := «to» }
    let s3 := alloc.vec.Vec.deref spots
    let out1 ← firm.dispute.asks.values label s1 s2 s3 out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pads]: loop 1:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.pads_loop1
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (lane : Std.Usize)
  (v : alloc.vec.Vec program.firm.Load) (i : Std.Usize) (i1 : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (keys1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (sets : alloc.vec.Vec Std.U32) (label : firm.pads.Label) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.pads_loop1.body p lane v i i1
      keys1 sets label iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pads]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.pads
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (place : Std.Usize) (lane : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← firm.dispute.asks.carrier v.plan place
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v1, i, i1) := val
    let load ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) v1 i
    let i2 ← load.senders >>> self.me
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 0#u32
    then ok none
    else
      let b ← firm.dispute.asks.packed load
      if b
      then
        let i4 ← i1 + lane
        let i5 ← i4 % load.ask.count
        let all ← firm.dispute.asks.entries v.plan load i5
        let s := alloc.vec.Vec.deref all
        let (b1, out) ←
          firm.dispute.answer.forms fieldWholeInst v cache s (alloc.vec.Vec.new
            Std.U8)
        if b1
        then
          let p ← firm.dispute.answer.Own.keys fieldWholeInst self load
          let label ← firm.dispute.answer.label v self.setup place
          let (keys1, sets) := p
          let i6 := alloc.vec.Vec.len sets
          let i7 ← core.num.Usize.div_ceil i6 lanes.LANES
          let out1 ←
            firm.dispute.answer.Own.pads_loop0
              { start := 0#usize, «end» := i7 } v.plan lane v1 i i1 out keys1
              sets label
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) keys1
          ok (some out1)
        else ok none
      else
        let p ← firm.dispute.answer.Own.keys fieldWholeInst self load
        let label ← firm.dispute.answer.label v self.setup place
        let (keys1, sets) := p
        let i4 := alloc.vec.Vec.len sets
        let i5 ← core.num.Usize.div_ceil i4 lanes.LANES
        let out ←
          firm.dispute.answer.Own.pads_loop1 { start := 0#usize, «end» := i5 }
            v.plan lane v1 i i1 (alloc.vec.Vec.new Std.U8) keys1 sets label
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) keys1
        ok (some out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pads_at]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.pads_at
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (other : Std.Usize) (place : Std.Usize) (lane : Std.Usize)
  (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i ← 1#u32 <<< self.me
  let i1 ← 1#u32 <<< other
  let pair ← lift (i ||| i1)
  let o ← firm.dispute.asks.carrier v.plan place
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← firm.dispute.asks.Spot.of v.plan val lane pair
    let l ← firm.dispute.answer.label v self.setup place
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) self.crew.pairs other
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ a ]))
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ pair ]))
    let s3 ←
      lift (Array.to_slice
        (Array.make 1#usize [
          { s with «class» := firm.pads.Class.Long, count, step := 1#usize }
          ]))
    let bytes ← firm.dispute.asks.values l s1 s2 s3 (alloc.vec.Vec.new Std.U8)
    let s4 := alloc.vec.Vec.deref bytes
    let r ← wire.take_residues s4 count
    core.result.Result.ok r
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U32) residual

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::shared_pads]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.shared_pads_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (c : firm.crew.Crew) (r : check.trace.Replay)
  (t : T) (s : Slice T) (p : program.Plan) (s1 : store.Store)
  (a1 : Array Std.U8 64#usize) (s2 : Slice (Array Std.U8 64#usize))
  (i1 : Std.U64) (other : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (before : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (Option (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some k1 =>
    let s3 := alloc.vec.Vec.deref before
    let (first, «end») ← firm.dispute.answer.within s3 k1 «from» «to»
    if first < «end»
    then
      let s4 ← firm.dispute.asks.summed p
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          places k1
      let s5 ← Slice.index_usize s4 i2
      let place := s5.place
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          before k1
      let i4 ← first - i3
      let i5 ← «end» - first
      let o1 ←
        firm.dispute.answer.Own.pads_at fieldWholeInst
          { me := i, setup := a, crew := c, replay := r, word := t, gap := s }
          { plan := p, store := s1, rid := a1, views := s2, without := i1 }
          other place i4 i5
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s6 := alloc.vec.Vec.deref val
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s6
        ok (cont (iter1, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U32) residual
        ok (done o2)
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::shared_pads]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.shared_pads_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (c : firm.crew.Crew) (r : check.trace.Replay)
  (t : T) (s : Slice T) (p : program.Plan) (s1 : store.Store)
  (a1 : Array Std.U8 64#usize) (s2 : Slice (Array Std.U8 64#usize))
  (i1 : Std.U64) (other : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (before : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.shared_pads_loop.body
      fieldWholeInst i a c r t s p s1 a1 s2 i1 other «from» «to» places before
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::shared_pads]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.shared_pads
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (other : Std.Usize) («from» : Std.Usize) («to» : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i ← 1#u32 <<< self.me
  let i1 ← 1#u32 <<< other
  let pair ← lift (i ||| i1)
  let p ← firm.dispute.asks.shared v.plan pair
  let i2 ← «to» - «from»
  let out := alloc.vec.Vec.with_capacity Std.U32 i2
  let (places, before) := p
  let i3 := alloc.vec.Vec.len places
  firm.dispute.answer.Own.shared_pads_loop fieldWholeInst
    { start := 0#usize, «end» := i3 } self.me self.setup self.crew self.replay
    self.word self.gap v.plan v.store v.rid v.views v.without other «from» «to»
    places before out

/-- [seed_engine::firm::dispute::answer::pair_weights]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.pair_weights_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) («from» : Std.Usize)
  («to» : Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (before : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cache : firm.dispute.sums.Cache) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.sums.Cache × (alloc.vec.Vec T)) ((Option (alloc.vec.Vec T)) ×
    firm.dispute.sums.Cache))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out, cache))
  | some k1 =>
    let s2 := alloc.vec.Vec.deref before
    let (first, «end») ← firm.dispute.answer.within s2 k1 «from» «to»
    if first < «end»
    then
      let s3 ← firm.dispute.asks.summed p
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          places k1
      let s4 ← Slice.index_usize s3 i1
      let tie := s4.tie
      let (o1, c) ←
        firm.dispute.sums.Cache.link cache
          { plan := p, store := s, rid := a, views := s1, without := i }
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            before k1
        let i3 ← first - i2
        let i4 ← «end» - first
        let v ← firm.dispute.folds.tie_weights fieldWholeInst val tie i3 i4
        let s5 := alloc.vec.Vec.deref v
        let out1 ←
          alloc.vec.Vec.extend_from_slice
            fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst
            out s5
        ok (cont (iter1, c, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec T) residual
        ok (done (o2, c))
    else ok (cont (iter1, cache, out))

/-- [seed_engine::firm::dispute::answer::pair_weights]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.pair_weights_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache) («from» : Std.Usize)
  («to» : Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (before : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec T) :
  Result ((Option (alloc.vec.Vec T)) × firm.dispute.sums.Cache)
  := do
  loop
    (fun (iter1, cache1, out1) => firm.dispute.answer.pair_weights_loop.body
      fieldWholeInst p s a s1 i «from» «to» places before iter1 cache1 out1)
    (iter, cache, out)

/-- [seed_engine::firm::dispute::answer::pair_weights]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.pair_weights
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (pair : Std.U32) («from» : Std.Usize) («to» : Std.Usize) :
  Result ((Option (alloc.vec.Vec T)) × firm.dispute.sums.Cache)
  := do
  let p ← firm.dispute.asks.shared v.plan pair
  let i ← «to» - «from»
  let out := alloc.vec.Vec.with_capacity T i
  let (places, before) := p
  let i1 := alloc.vec.Vec.len places
  firm.dispute.answer.pair_weights_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } v.plan v.store v.rid v.views v.without
    cache «from» «to» places before out

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::weighed_pads]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.weighed_pads_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (cuts : Slice Std.Usize) («from» : Std.Usize)
  (base : firm.dispute.field.Base) (pads1 : alloc.vec.Vec Std.U32)
  (weights : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let s := alloc.vec.Vec.deref weights
    let s1 := alloc.vec.Vec.deref pads1
    let i ← Slice.index_usize cuts k1
    let i1 ← i - «from»
    let i2 ← k1 + 1#usize
    let i3 ← Slice.index_usize cuts i2
    let i4 ← i3 - «from»
    let t ← firm.dispute.answer.weigh fieldWholeInst base s s1 i1 i4
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::weighed_pads]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.weighed_pads_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (cuts : Slice Std.Usize)
  («from» : Std.Usize) (base : firm.dispute.field.Base)
  (pads1 : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec T)
  (weights : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.weighed_pads_loop.body
      fieldWholeInst cuts «from» base pads1 weights iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::weighed_pads]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.weighed_pads
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (other : Std.Usize)
  (cuts : Slice Std.Usize) :
  Result ((Option (alloc.vec.Vec T)) × firm.dispute.sums.Cache)
  := do
  let «from» ← Slice.index_usize cuts 0#usize
  let i := Slice.len cuts
  let i1 ← i - 1#usize
  let «to» ← Slice.index_usize cuts i1
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  let o ←
    firm.dispute.answer.Own.shared_pads fieldWholeInst self v other «from» «to»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← 1#u32 <<< self.me
    let i3 ← 1#u32 <<< other
    let i4 ← lift (i2 ||| i3)
    let (o1, cache1) ←
      firm.dispute.answer.pair_weights fieldWholeInst v cache i4 «from» «to»
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i5 := Slice.len cuts
      let i6 ← i5 - 1#usize
      let out ←
        firm.dispute.answer.Own.weighed_pads_loop fieldWholeInst
          { start := 0#usize, «end» := i6 } cuts «from» base val
          (alloc.vec.Vec.new T) val1
      ok (some out, cache1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec T) residual
      ok (o2, cache1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec T) residual
    ok (o1, cache)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::with_one]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.with_one
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (other : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × firm.dispute.sums.Cache × (alloc.vec.Vec Std.U8))
  := do
  let i ← 1#u32 <<< self.me
  let i1 ← 1#u32 <<< other
  let i2 ← lift (i ||| i1)
  let (places, before) ← firm.dispute.asks.shared v.plan i2
  let b ← alloc.vec.Vec.is_empty Global places
  if b
  then ok (true, cache, out)
  else
    let i3 := alloc.vec.Vec.len places
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        before i3
    let s ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, i4 ]))
    let (o, cache1) ←
      firm.dispute.answer.Own.weighed_pads fieldWholeInst self v cache other s
    match o with
    | none => ok (false, cache1, out)
    | some sums =>
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums
          0#usize
      let out1 ← fieldWholeInst.put t out
      ok (true, cache1, out1)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::with_all]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.with_all_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (c : firm.crew.Crew) (r : check.trace.Replay)
  (t : T) (s : Slice T) (p : program.Plan) (s1 : store.Store)
  (a1 : Array Std.U8 64#usize) (s2 : Slice (Array Std.U8 64#usize))
  (i1 : Std.U64) (others : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cache : firm.dispute.sums.Cache)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.sums.Cache × (alloc.vec.Vec Std.U8)) (Bool ×
    firm.dispute.sums.Cache × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (true, cache, out))
  | some k1 =>
    let i2 ← Slice.index_usize others k1
    let (b, cache1, out1) ←
      firm.dispute.answer.Own.with_one fieldWholeInst
        { me := i, setup := a, crew := c, replay := r, word := t, gap := s }
        { plan := p, store := s1, rid := a1, views := s2, without := i1 } cache
        i2 out
    if b
    then ok (cont (iter1, cache1, out1))
    else ok (done (false, cache1, out1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::with_all]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.with_all_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (c : firm.crew.Crew) (r : check.trace.Replay)
  (t : T) (s : Slice T) (p : program.Plan) (s1 : store.Store)
  (a1 : Array Std.U8 64#usize) (s2 : Slice (Array Std.U8 64#usize))
  (i1 : Std.U64) (cache : firm.dispute.sums.Cache) (others : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × firm.dispute.sums.Cache × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, cache1, out1) => firm.dispute.answer.Own.with_all_loop.body
      fieldWholeInst i a c r t s p s1 a1 s2 i1 others iter1 cache1 out1)
    (iter, cache, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::with_all]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.with_all
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (others : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × firm.dispute.sums.Cache × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len others
  firm.dispute.answer.Own.with_all_loop fieldWholeInst
    { start := 0#usize, «end» := i } self.me self.setup self.crew self.replay
    self.word self.gap v.plan v.store v.rid v.views v.without cache others out

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::ties]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.ties
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (self : firm.dispute.answer.Own T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (held : H)
  («public» : firm.dispute.asks.Public T) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.dispute.sums.Cache ×
    (firm.dispute.asks.Public T))
  := do
  let i ← 1#u32 <<< self.me
  let i1 ← lift (~~~ i)
  let i2 ← lift (v.plan.parties.preparers &&& i1)
  let others ← program.members i2
  let (b, cache1, public1, out) ←
    firm.dispute.answer.tie_parts fieldWholeInst HeldInst v cache held «public»
      (alloc.vec.Vec.new Std.U8)
  if b
  then
    let r ← fieldWholeInst.RING
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq r program.Ring.F
    if b1
    then
      let s := alloc.vec.Vec.deref others
      let (b2, cache2, out1) ←
        firm.dispute.answer.Own.with_all fieldWholeInst self v cache1 s out
      if b2
      then ok (some out1, cache2, public1)
      else ok (none, cache2, public1)
    else ok (some out, cache1, public1)
  else ok (none, cache1, public1)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::terms]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.terms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  («public» : firm.dispute.asks.Public T) (test : program.firm.Test)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v1 ← firm.dispute.asks.cuts «from» «to»
  let s := alloc.vec.Vec.deref v1
  let v2 ← firm.dispute.answer.Own.factors fieldWholeInst self v test
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← firm.dispute.rows.Rows.terms fieldWholeInst «public».rows v s s1
  let s2 := alloc.vec.Vec.deref v3
  firm.dispute.answer.put_all fieldWholeInst s2 (alloc.vec.Vec.new Std.U8)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::in_pair]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.in_pair
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (pair : Std.Usize) :
  Result Bool
  := do
  let r ← fieldWholeInst.RING
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq r program.Ring.F
  if b
  then
    let i ← lift (UScalar.cast .U64 pair)
    let i1 ← core.num.U64.count_ones i
    if i1 = 2#u32
    then
      let i2 ← pair >>> self.me
      let i3 ← lift (i2 &&& 1#usize)
      ok (i3 = 1#usize)
    else ok false
  else ok false

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pair]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.answer.Own.pair_loop.body
  (base : firm.dispute.field.Base) (pads1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pads1
        k1
    let a ← firm.dispute.field.pt i
    let out1 ← firm.dispute.field.Base.put base a out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pair]: loop 0:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.answer.Own.pair_loop
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (out : alloc.vec.Vec Std.U8) (pads1 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.answer.Own.pair_loop.body base pads1
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::pair]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.pair
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.answer.Own T) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (pair : Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.dispute.sums.Cache)
  := do
  let i ← 1#usize <<< self.me
  let i1 ← lift (~~~ i)
  let i2 ← lift (pair &&& i1)
  let i3 ← core.num.Usize.trailing_zeros i2
  let other ← lift (UScalar.cast .Usize i3)
  let i4 ← lift (UScalar.cast .U32 pair)
  let (_, before) ← firm.dispute.asks.shared v.plan i4
  if «from» >= «to»
  then ok (none, cache)
  else
    let i5 := alloc.vec.Vec.len before
    let i6 ← i5 - 1#usize
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        before i6
    if «to» > i7
    then ok (none, cache)
    else
      let r ← fieldWholeInst.RING
      let base ← firm.dispute.field.Base.of v.plan.terms r
      let i8 ← «to» - «from»
      if i8 > firm.dispute.asks.PARTS
      then
        let v1 ← firm.dispute.asks.cuts «from» «to»
        let s := alloc.vec.Vec.deref v1
        let (o, cache1) ←
          firm.dispute.answer.Own.weighed_pads fieldWholeInst self v cache
            other s
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 := alloc.vec.Vec.deref val
          let out ←
            firm.dispute.answer.put_all fieldWholeInst s1 (alloc.vec.Vec.new
              Std.U8)
          ok (some out, cache1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o1 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (alloc.vec.Vec Std.U8) residual
          ok (o1, cache1)
      else
        let o ←
          firm.dispute.answer.Own.shared_pads fieldWholeInst self v other
            «from» «to»
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i9 := alloc.vec.Vec.len val
          let out ←
            firm.dispute.answer.Own.pair_loop { start := 0#usize, «end» := i9 }
              base (alloc.vec.Vec.new Std.U8) val
          ok (some out, cache)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o1 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (alloc.vec.Vec Std.U8) residual
          ok (o1, cache)

/-- [seed_engine::firm::dispute::answer::{seed_engine::firm::dispute::answer::Own<'_0, T>}::answer]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.Own.answer
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (self : firm.dispute.answer.Own T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (held : H)
  («public» : firm.dispute.asks.Public T) (ask : firm.dispute.asks.Ask) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.dispute.sums.Cache ×
    (firm.dispute.asks.Public T))
  := do
  let s ← firm.dispute.asks.tests v.plan
  let test ← Slice.index_usize s ask.test
  let a ← Array.index_usize ask.n 0#usize
  let b ← Array.index_usize ask.n 1#usize
  let c ← Array.index_usize ask.n 2#usize
  match ask.kind.val with
  | 0 =>
    let v1 ← firm.dispute.answer.Own.start fieldWholeInst self v.store test
    ok (some v1, cache, «public»)
  | 1 =>
    let b1 ← alloc.vec.Vec.is_empty Global test.levels
    if b1
    then ok (none, cache, «public»)
    else
      let v1 ←
        firm.dispute.answer.Own.levels fieldWholeInst self v cache «public»
      ok (some v1, cache, «public»)
  | 2 =>
    firm.dispute.answer.cut fieldWholeInst HeldInst v cache held «public» ask.n
  | 3 =>
    if a < b
    then
      let i ← firm.dispute.rows.Rows.len fieldWholeInst «public».rows
      if b <= i
      then
        let v1 ←
          firm.dispute.answer.Own.terms fieldWholeInst self v «public» test a b
        ok (some v1, cache, «public»)
      else ok (none, cache, «public»)
    else ok (none, cache, «public»)
  | 4 =>
    let s1 := alloc.vec.Vec.deref «public».rows.lines
    let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s1 a
    if b1
    then
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Line) v.plan.lines a
      if b < l.count
      then
        let l1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Line) v.plan.lines a
        let v1 ← firm.dispute.answer.row fieldWholeInst v cache l1 b
        ok (some v1, cache, «public»)
      else ok (none, cache, «public»)
    else ok (none, cache, «public»)
  | 5 =>
    let b1 ← firm.dispute.answer.padded v.plan a b
    if b1
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) v.plan.steps a
      let c1 ← program.firm.class s1.ring
      let r ← fieldWholeInst.RING
      let c2 ← program.firm.class r
      let b2 ← firm.pads.Class.Insts.CoreCmpPartialEqClass.eq c1 c2
      if b2
      then
        let o ← firm.dispute.answer.Own.pads fieldWholeInst self v cache a b
        ok (o, cache, «public»)
      else ok (none, cache, «public»)
    else ok (none, cache, «public»)
  | 6 =>
    let b1 ← alloc.vec.Vec.is_empty Global test.gap
    if b1
    then ok (none, cache, «public»)
    else
      firm.dispute.answer.Own.ties fieldWholeInst HeldInst self v cache held
        «public»
  | 7 =>
    let b1 ← firm.dispute.answer.Own.in_pair fieldWholeInst self a
    if b1
    then
      let (o, cache1) ←
        firm.dispute.answer.Own.pair fieldWholeInst self v cache a b c
      ok (o, cache1, «public»)
    else ok (none, cache, «public»)
  | _ => ok (none, cache, «public»)

/-- [seed_engine::firm::dispute::answer::keyed]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.keyed
  (load : program.firm.Load) (covers : Slice Std.U32) (set : Std.U32) :
  Result Bool
  := do
  let b ← firm.dispute.asks.packed load
  if b
  then core.slice.Slice.contains core.cmp.PartialEqU32 covers set
  else
    let i ← core.num.U32.count_ones set
    if i = 2#u32
    then
      let i1 ← lift (~~~ load.senders)
      let i2 ← lift (set &&& i1)
      ok (i2 = 0#u32)
    else ok false

/-- [seed_engine::firm::dispute::answer::quarrel]:
    Source: 'seed-engine/src/firm/dispute/answer.rs' -/
def _root_.seed_engine.firm.dispute.answer.quarrel
  (v : firm.dispute.sums.View) (covers : Slice Std.U32)
  (a : Array Std.Usize 3#usize) :
  Result (Option firm.spot.Spot)
  := do
  let place ← Array.index_usize a 0#usize
  let lane ← Array.index_usize a 1#usize
  let set ← Array.index_usize a 2#usize
  let b ← firm.dispute.answer.padded v.plan place lane
  if b
  then
    let o ← firm.dispute.asks.carrier v.plan place
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let set1 ← lift (UScalar.cast .U32 set)
      let (v1, i, _) := val
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.firm.Load) v1 i
      let keyed ← firm.dispute.answer.keyed l covers set1
      let s ← firm.dispute.asks.Spot.of v.plan val lane set1
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) v.plan.steps place
      let i1 ← s1.round - 1#usize
      let view ← Slice.index_usize v.views i1
      if keyed
      then
        ok (some
          {
            rid := v.rid,
            set := set1,
            «class» := s.class,
            round := s1.round,
            view,
            first := s.at,
            count := s.count,
            step := s.step
          })
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        firm.spot.Spot residual
  else ok none

end seed_engine
