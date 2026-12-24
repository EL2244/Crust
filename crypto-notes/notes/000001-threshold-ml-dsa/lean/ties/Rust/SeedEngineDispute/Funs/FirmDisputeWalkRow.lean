-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAnswer
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeRows
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.SeedEngineDispute.Funs.FirmDisputeWalk
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::walk::row::row_term]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.row_term_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (factors : Slice T)
  (row : alloc.vec.Vec (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (sum : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let t ← Slice.index_usize factors s
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) row s
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times t v.whole
    let sum1 ← fieldWholeInst.checkBigInst.WholeInst.plus sum t1
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::dispute::walk::row::row_term]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.row_term_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (factors : Slice T)
  (row : alloc.vec.Vec (firm.dispute.sums.Value T)) (sum : T) :
  Result T
  := do
  loop
    (fun (iter1, sum1) => firm.dispute.walk.row.row_term_loop.body
      fieldWholeInst factors row iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::dispute::walk::row::row_term]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.row_term
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (p : (program.Line × Std.Usize))
  (r : firm.dispute.rows.Reads) (c : Slice (firm.dispute.sums.Value T))
  (factors : Slice T) :
  Result T
  := do
  let (line, lane) := p
  let r1 ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r1
  let slot ← lift (core.option.Option.unwrap_or line.slot 0#usize)
  let row ← firm.dispute.rows.parts fieldWholeInst v.plan.terms line r c
  let sum ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let row1 ←
    match line.public with
    | none => ok row
    | some p1 =>
      do
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.sums.Value T)) row slot
      let d ← store.Store.public v.store p1
      let v2 ←
        firm.dispute.sums.Value.of fieldWholeInst base line.ring d line.count
          lane
      let v3 ← firm.dispute.sums.Value.minus fieldWholeInst v1 base v2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.sums.Value T)) row slot
      ok (index_mut_back v3)
  let i := alloc.vec.Vec.len row1
  firm.dispute.walk.row.row_term_loop fieldWholeInst
    { start := 0#usize, «end» := i } factors row1 sum

/-- [seed_engine::firm::dispute::walk::row::forms]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.forms_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache) («at» : (Std.Usize × Std.Usize))
  (r : firm.dispute.rows.Reads)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (firm.dispute.sums.Value T)))) (alloc.vec.Vec (alloc.vec.Vec
    (firm.dispute.sums.Value T))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize claims j
    let s2 := alloc.vec.Vec.deref v
    let v1 ←
      firm.dispute.answer.term fieldWholeInst
        ({ plan := p, store := s, rid := a, views := s1, without := i }, cache)
        «at» r s2
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::row::forms]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.forms_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache)
  («at» : (Std.Usize × Std.Usize)) (r : firm.dispute.rows.Reads)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (out : alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.row.forms_loop.body fieldWholeInst
      p s a s1 i cache «at» r claims iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::row::forms]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.forms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  («at» : (Std.Usize × Std.Usize)) (r : firm.dispute.rows.Reads)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let i := Slice.len claims
  firm.dispute.walk.row.forms_loop fieldWholeInst
    { start := 0#usize, «end» := i } v.plan v.store v.rid v.views v.without
    cache «at» r claims (alloc.vec.Vec.new (alloc.vec.Vec
    (firm.dispute.sums.Value T)))

/-- [seed_engine::firm::dispute::walk::row::owners]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.owners
  (plan : program.Plan) : Result (Slice (Std.Usize × Std.Usize)) := do
  match plan.firm with
  | none =>
    Shared0Slice.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize)
  | some firm1 => ok (alloc.vec.Vec.deref firm1.owners)

/-- [seed_engine::firm::dispute::walk::row::owner]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.owner_loop.body
  (line : Std.Usize) (all : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done 0#u32)
  | some k1 =>
    let (i, _) ← Slice.index_usize all k1
    if i = line
    then
      let (_, i1) ← Slice.index_usize all k1
      let i2 ← 1#u32 <<< i1
      ok (done i2)
    else ok (cont iter1)

/-- [seed_engine::firm::dispute::walk::row::owner]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.owner_loop
  (iter : core.ops.range.Range Std.Usize) (line : Std.Usize)
  (all : Slice (Std.Usize × Std.Usize)) :
  Result Std.U32
  := do
  loop
    (fun iter1 => firm.dispute.walk.row.owner_loop.body line all iter1)
    iter

/-- [seed_engine::firm::dispute::walk::row::owner]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.owner
  (plan : program.Plan) (line : Std.Usize) : Result Std.U32 := do
  let all ← firm.dispute.walk.row.owners plan
  let i := Slice.len all
  firm.dispute.walk.row.owner_loop { start := 0#usize, «end» := i } line all

/-- [seed_engine::firm::dispute::walk::row::over_slots]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.over_slots_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (terms1 : keys.Terms) (panel : Std.U32) (j : Std.Usize)
  (parts : Slice (firm.dispute.sums.Value T)) (base : firm.dispute.field.Base)
  (iter : core.ops.range.Range Std.Usize) (sum : firm.dispute.sums.Value T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Value T)) (firm.dispute.sums.Value T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let a ← firm.dispute.field.Base.slot base terms1 s
    let weight ← firm.dispute.field.Base.weight base panel j a
    let v ← Slice.index_usize parts s
    let a1 ← firm.dispute.field.Base.mul base weight v.small
    let a2 ← firm.dispute.field.Base.add base sum.small a1
    let t ← fieldWholeInst.small base weight
    let v1 ← Slice.index_usize parts s
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times t v1.whole
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.plus sum.whole t1
    ok (cont (iter1, { small := a2, whole := t2 }))

/-- [seed_engine::firm::dispute::walk::row::over_slots]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.over_slots_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (panel : Std.U32) (j : Std.Usize) (parts : Slice (firm.dispute.sums.Value T))
  (base : firm.dispute.field.Base) (sum : firm.dispute.sums.Value T) :
  Result (firm.dispute.sums.Value T)
  := do
  loop
    (fun (iter1, sum1) => firm.dispute.walk.row.over_slots_loop.body
      fieldWholeInst terms1 panel j parts base iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::dispute::walk::row::over_slots]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.over_slots
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (terms1 : keys.Terms) (panel : Std.U32) (j : Std.Usize)
  (parts : Slice (firm.dispute.sums.Value T)) :
  Result (firm.dispute.sums.Value T)
  := do
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of terms1 r
  let sum ←
    firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
      fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
  let i := Slice.len parts
  firm.dispute.walk.row.over_slots_loop fieldWholeInst
    { start := 0#usize, «end» := i } terms1 panel j parts base sum

/-- [seed_engine::firm::dispute::walk::row::sent]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.sent
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (terms1 : keys.Terms) (step : program.Step) (j : Std.Usize)
  (slot : Std.Usize) (parts : Slice (firm.dispute.sums.Value T)) :
  Result (firm.dispute.sums.Value T)
  := do
  let b := core.option.Option.is_some step.packed
  if b
  then Slice.index_usize parts slot
  else
    let r ← fieldWholeInst.RING
    let base ← firm.dispute.field.Base.of terms1 r
    let sum ←
      firm.dispute.walk.row.over_slots fieldWholeInst terms1 step.senders j
        parts
    let (r1, b1) ←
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
    if b1
    then
      let i ← firm.dispute.walk.bits r1
      let i1 ← firm.dispute.field.Base.coordinate base sum.small 0#usize i
      let i2 ← lift (UScalar.cast .U32 i1)
      let a ← firm.dispute.field.pt i2
      firm.dispute.sums.Value.impl.small fieldWholeInst base a
    else ok sum

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::factor]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.Walk.factor
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (line : program.Line) :
  Result T
  := do
  let lane ← Array.index_usize self.ask.n 1#usize
  let i ← Array.index_usize self.ask.n 2#usize
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.public.rows.starts i
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      self.public.rows.weights { start := i1 }
  firm.dispute.rows.factor fieldWholeInst line s lane

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::false_terms]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.Walk.false_terms_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (l : program.Line) (i1 : Std.Usize)
  (r : firm.dispute.rows.Reads)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (before : Slice T) (factor : T) (iter : core.ops.range.Range Std.Usize)
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v ← Slice.index_usize claims j
    let s2 := alloc.vec.Vec.deref v
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        T)) self.factors j
    let s3 := alloc.vec.Vec.deref v1
    let t ←
      firm.dispute.walk.row.row_term fieldWholeInst
        { plan := p, store := s, rid := a, views := s1, without := i } (l, i1)
        r s2 s3
    let term ← fieldWholeInst.checkBigInst.WholeInst.times t factor
    let t1 ← Slice.index_usize before j
    let b ← fieldWholeInst.same term t1
    let i2 ← lift (UScalar.cast_fromBool .U32 (¬ b))
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.all j
    let i4 ← i2 <<< i3
    let bad1 ← lift (bad ||| i4)
    ok (cont (iter1, bad1))

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::false_terms]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.Walk.false_terms_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (l : program.Line)
  (i1 : Std.Usize) (r : firm.dispute.rows.Reads)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (before : Slice T) (factor : T) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => firm.dispute.walk.row.Walk.false_terms_loop.body
      fieldWholeInst self p s a s1 i l i1 r claims before factor iter1 bad1)
    (iter, bad)

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::false_terms]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.Walk.false_terms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (row : (program.Line × Std.Usize)) (r : firm.dispute.rows.Reads)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (before : Slice T) :
  Result Std.U32
  := do
  let (l, i) := row
  let factor ← firm.dispute.walk.row.Walk.factor fieldWholeInst self l
  let i1 := Slice.len claims
  firm.dispute.walk.row.Walk.false_terms_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } self v.plan v.store v.rid v.views
    v.without l i r claims before factor 0#u32

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::false_parts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.Walk.false_parts_loop.body
  {T : Type} (self : firm.dispute.walk.Walk T) (base : firm.dispute.field.Base)
  (r : program.Ring)
  (forms : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (parts : Slice (Array Std.U64 8#usize)) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v ← Slice.index_usize forms j
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v slot
    let a ← Slice.index_usize parts j
    let i ← firm.dispute.walk.bits r
    let b ← firm.dispute.walk.agree base v1.small a i
    let i1 ← lift (UScalar.cast_fromBool .U32 (¬ b))
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.all j
    let i3 ← i1 <<< i2
    let bad1 ← lift (bad ||| i3)
    ok (cont (iter1, bad1))

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::false_parts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.Walk.false_parts_loop
  {T : Type} (iter : core.ops.range.Range Std.Usize)
  (self : firm.dispute.walk.Walk T) (base : firm.dispute.field.Base)
  (r : program.Ring)
  (forms : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (parts : Slice (Array Std.U64 8#usize)) (slot : Std.Usize) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => firm.dispute.walk.row.Walk.false_parts_loop.body self
      base r forms parts slot iter1 bad1)
    (iter, bad)

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::false_parts]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.Walk.false_parts
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (base : firm.dispute.field.Base)
  (line : program.Line)
  (forms : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (parts : Slice (Array Std.U64 8#usize)) :
  Result Std.U32
  := do
  let slot ← lift (core.option.Option.unwrap_or line.slot 0#usize)
  let i := Slice.len forms
  firm.dispute.walk.row.Walk.false_parts_loop { start := 0#usize, «end» := i }
    self base line.ring forms parts slot 0#u32

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_lane]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.Walk.unfit_lane_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan)
  (v : alloc.vec.Vec (program.Wire × Std.Usize))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize)) v k1
    let v1 ← firm.dispute.walk.column fieldWholeInst claims k1
    let s := alloc.vec.Vec.deref v1
    let b ← firm.dispute.walk.Walk.fit fieldWholeInst self plan (some w) s
    if b
    then ok (cont iter1)
    else ok (done o)

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_lane]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.Walk.unfit_lane_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (plan : program.Plan) (v : alloc.vec.Vec (program.Wire × Std.Usize))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.row.Walk.unfit_lane_loop.body
      fieldWholeInst self plan v claims iter1)
    iter

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_lane]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.Walk.unfit_lane
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan)
  (r : firm.dispute.rows.Reads)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len r.lanes
  firm.dispute.walk.row.Walk.unfit_lane_loop fieldWholeInst
    { start := 0#usize, «end» := i } self plan r.lanes claims

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::all_sent]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.row.Walk.all_sent_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (terms1 : keys.Terms) (step : program.Step)
  (slot : Std.Usize)
  (forms : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Value T))) (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.all j
    let v ← Slice.index_usize forms j
    let s := alloc.vec.Vec.deref v
    let v1 ← firm.dispute.walk.row.sent fieldWholeInst terms1 step i slot s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::all_sent]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.row.Walk.all_sent_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (terms1 : keys.Terms) (step : program.Step) (slot : Std.Usize)
  (forms : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.row.Walk.all_sent_loop.body
      fieldWholeInst self terms1 step slot forms iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::all_sent]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.Walk.all_sent
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (terms1 : keys.Terms) (step : program.Step)
  (slot : Std.Usize)
  (forms : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  let i := Slice.len forms
  firm.dispute.walk.row.Walk.all_sent_loop fieldWholeInst
    { start := 0#usize, «end» := i } self terms1 step slot forms
    (alloc.vec.Vec.new (firm.dispute.sums.Value T))

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::after_row]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.Walk.after_row
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan)
  (place : Option Std.Usize)
  (forms : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  match place with
  | none => ok (firm.dispute.walk.STUCK, self)
  | some place1 =>
    let «at» ← Array.index_usize self.ask.n 0#usize
    let lane ← Array.index_usize self.ask.n 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps place1
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines «at»
    let i ← lift (core.option.Option.unwrap_or l.slot 0#usize)
    let sent ←
      firm.dispute.walk.row.Walk.all_sent fieldWholeInst self plan.terms s i
        forms
    firm.dispute.walk.Walk.pads fieldWholeInst self plan place1 lane sent

/-- [seed_engine::firm::dispute::walk::row::{seed_engine::firm::dispute::walk::Walk<T>}::row]:
    Source: 'seed-engine/src/firm/dispute/walk/row.rs' -/
def _root_.seed_engine.firm.dispute.walk.row.Walk.row
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (t : ((Slice T) × (Slice (Array Std.U64 8#usize)) × Bool))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache)
  := do
  let (before, parts, term) := t
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  let «at» ← Array.index_usize self.ask.n 0#usize
  let lane ← Array.index_usize self.ask.n 1#usize
  let line ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
      v.plan.lines «at»
  let r1 ← firm.dispute.rows.reads v.plan line lane
  let b ← program.Ring.whole line.ring
  let i := alloc.vec.Vec.len r1.lanes
  let v1 ← alloc.vec.from_elem core.clone.CloneBool b i
  let s := alloc.vec.Vec.deref v1
  let r2 ← firm.dispute.walk.Walk.read fieldWholeInst self base answers s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let forms ←
      firm.dispute.walk.row.forms fieldWholeInst v cache («at», lane) r1 s1
    let i1 ←
      if term
      then
        let s2 := alloc.vec.Vec.deref val
        firm.dispute.walk.row.Walk.false_terms fieldWholeInst self v (line,
          lane) r1 s2 before
      else
        let s2 := alloc.vec.Vec.deref forms
        firm.dispute.walk.row.Walk.false_parts fieldWholeInst self base line s2
          parts
    let r3 ← firm.dispute.walk.named i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref val
      let o ←
        firm.dispute.walk.row.Walk.unfit_lane fieldWholeInst self v.plan r1 s2
      match o with
      | none =>
        let i2 ← firm.dispute.walk.row.owner v.plan «at»
        let r4 ← firm.dispute.walk.named i2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          if term
          then
            let o1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (Option Std.Usize)) cache.places «at»
            let s3 := alloc.vec.Vec.deref forms
            let (n, self1) ←
              firm.dispute.walk.row.Walk.after_row fieldWholeInst self 
                v.plan o1 s3
            ok (core.result.Result.Ok n, self1, cache)
          else ok (core.result.Result.Ok firm.dispute.walk.STUCK, self, cache)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              firm.dispute.Next (core.convert.FromSame firm.dispute.Next)
              residual
          ok (r5, self, cache)
      | some k1 =>
        let (w, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (program.Wire × Std.Usize)) r1.lanes k1
        let (_, i2) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (program.Wire × Std.Usize)) r1.lanes k1
        let s3 := alloc.vec.Vec.deref val
        let (n, self1, cache1) ←
          firm.dispute.walk.Walk.descend fieldWholeInst OuterInst self v cache
            outer (firm.dispute.Read.Lane w i2) (s3, k1)
        ok (core.result.Result.Ok n, self1, cache1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
      ok (r4, self, cache)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
    ok (r3, self, cache)

end seed_engine
