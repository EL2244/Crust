-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.CoreSrcBorrow
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.LinkTrace
import Rust.Std.Extra.BTreeSet
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Value<T>}::minus]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.minus
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Value T) (base : firm.dispute.field.Base)
  (b : firm.dispute.sums.Value T) :
  Result (firm.dispute.sums.Value T)
  := do
  let a ← firm.dispute.field.Base.sub base self.small b.small
  let t ← fieldWholeInst.checkBigInst.WholeInst.minus self.whole b.whole
  ok { small := a, whole := t }

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Value<T>}::whole]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.impl.whole
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : T) :
  Result (firm.dispute.sums.Value T)
  := do
  let a := Array.repeat 8#usize 0#u64
  ok { small := a, whole := x }

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Value<T>}::small]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.impl.small
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (a : Array Std.U64 8#usize) :
  Result (firm.dispute.sums.Value T)
  := do
  let t ← fieldWholeInst.small base a
  ok { small := a, whole := t }

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Value<T>}::of]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.of
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (ring : program.Ring) (data : store.Data)
  (count : Std.Usize) (i : Std.Usize) :
  Result (firm.dispute.sums.Value T)
  := do
  let b ← program.Ring.whole ring
  if b
  then
    let s ← fieldWholeInst.checkBigInst.WholeInst.of data
    let t ← Slice.index_usize s i
    firm.dispute.sums.Value.impl.whole fieldWholeInst t
  else
    let a ← firm.dispute.field.Base.lane base data count i
    firm.dispute.sums.Value.impl.small fieldWholeInst base a

/-- [seed_engine::firm::dispute::sums::{impl core::default::Default for seed_engine::firm::dispute::sums::Value<T>}::default]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
  {T : Type} (coredefaultDefaultInst : core.default.Default T) :
  Result (firm.dispute.sums.Value T)
  := do
  let a ← core.default.DefaultArray.default 8#usize core.default.DefaultU64
  let t ← coredefaultDefaultInst.default
  ok { small := a, whole := t }

/-- [seed_engine::firm::dispute::sums::{impl core::clone::Clone for seed_engine::firm::dispute::sums::Value<T>}::clone]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.Insts.CoreCloneClone.clone
  {T : Type} (corecloneCloneInst : core.clone.Clone T)
  (self : firm.dispute.sums.Value T) :
  Result (firm.dispute.sums.Value T)
  := do
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.small
  let t ← corecloneCloneInst.clone self.whole
  ok { small := a, whole := t }

/-- Trait implementation: [seed_engine::firm::dispute::sums::{impl core::clone::Clone for seed_engine::firm::dispute::sums::Value<T>}]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.Value.Insts.CoreCloneClone {T : Type} (corecloneCloneInst
  : core.clone.Clone T) : core.clone.Clone (firm.dispute.sums.Value T) := {
  clone := firm.dispute.sums.Value.Insts.CoreCloneClone.clone
    corecloneCloneInst
}

/-- [seed_engine::firm::dispute::sums::point]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.point
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (w : program.Wire) (lane : Std.Usize) :
  Result (firm.dispute.sums.Value T)
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      v.plan.nodes w
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  let d ← store.Store.point v.store w
  let b ← store.Data.is_some d
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (program.Wire × program.Public))) cache.masks w
  if b
  then
    let d1 ← store.Store.point v.store w
    firm.dispute.sums.Value.of fieldWholeInst base node.ring d1 node.count lane
  else
    match o with
    | none =>
      let d1 ← store.Store.point v.store w
      firm.dispute.sums.Value.of fieldWholeInst base node.ring d1 node.count
        lane
    | some p =>
      let (out, p1) := p
      let d1 ← store.Store.public v.store p1
      let reply ←
        firm.dispute.sums.Value.of fieldWholeInst base node.ring d1 node.count
          lane
      let d2 ← store.Store.point v.store out
      let v1 ←
        firm.dispute.sums.Value.of fieldWholeInst base node.ring d2 node.count
          lane
      firm.dispute.sums.Value.minus fieldWholeInst v1 base reply

/-- [seed_engine::firm::dispute::asks::summed]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.summed
  (plan : program.Plan) : Result (Slice program.firm.Summed) := do
  match plan.firm with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default program.firm.Summed
  | some firm1 => ok (alloc.vec.Vec.deref firm1.summed)

/-- [seed_engine::firm::dispute::sums::carried]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.carried
  {H : Type} (HeldInst : firm.dispute.Held H) (held : H) (ring : program.Ring)
  (number : Std.Usize) :
  Result (Option (Array Std.U64 8#usize))
  := do
  let o ← firm.dispute.field.width ring
  let b := core.option.Option.is_some o
  if b
  then
    let o1 ← HeldInst.carried_wide held number
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ←
        ct.open (Array.Insts.CoreMarkerCopy 8#usize core.marker.CopyU64) val
      ok (some a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Array Std.U64 8#usize) residual
  else
    let o1 ← HeldInst.carried held number
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← ct.open core.marker.CopyU32 val
      let a ← firm.dispute.field.pt i
      ok (some a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Array Std.U64 8#usize) residual

/-- [seed_engine::firm::dispute::sums::lower]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.lower
  (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [seed_engine::firm::dispute::sums::weighed]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.weighed
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (factors : Slice T) (data : store.Data)
  (p : (program.Ring × Std.Usize)) (first : Std.Usize) :
  Result T
  := do
  let (ring, count) := p
  let b ← program.Ring.whole ring
  if b
  then
    let s ← fieldWholeInst.checkBigInst.WholeInst.of data
    let i := Slice.len factors
    let i1 ← first + i
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        T) s { start := first, «end» := i1 }
    fieldWholeInst.checkBigInst.WholeInst.dot factors s1
  else fieldWholeInst.lanes base data count first factors

/-- [seed_engine::firm::dispute::sums::alone]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.alone
  {T : Type} (b : firm.dispute.sums.Block T) : Result (Option Std.Usize) := do
  let b1 := core.option.Option.is_none b.two
  if b1
  then ok b.one
  else ok none

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::factor]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.factor
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (b : firm.dispute.sums.Block T) (scale : T)
  (i : Std.Usize) :
  Result T
  := do
  let (self1, out) ←
    match b.one with
    | none => ok (self, scale)
    | some «at» =>
      do
      let i1 ← «at» + i
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T)
          self.table i1
      let out1 ← fieldWholeInst.checkBigInst.WholeInst.times scale t
      ok (self, out1)
  match b.two with
  | none => ok out
  | some «at» =>
    let i1 ← «at» + i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) self1.table
        i1
    fieldWholeInst.checkBigInst.WholeInst.times out t

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::factors]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.Sum.factors_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (b : firm.dispute.sums.Block T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
    let t1 ← firm.dispute.sums.Sum.factor fieldWholeInst self b t i
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::factors]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.Sum.factors_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.sums.Sum T)
  (b : firm.dispute.sums.Block T) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.sums.Sum.factors_loop.body
      fieldWholeInst self b iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::factors]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.Sum.factors
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (b : firm.dispute.sums.Block T)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  firm.dispute.sums.Sum.factors_loop fieldWholeInst
    { start := «from», «end» := «to» } self b (alloc.vec.Vec.new T)

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::weigh]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.weigh
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (v : firm.dispute.sums.View)
  (b : firm.dispute.sums.Block T)
  (p : (store.Data × (program.Ring × Std.Usize)))
  (p1 : (Std.Usize × Std.Usize)) :
  Result T
  := do
  let (data, shape) := p
  let («from», «to») := p1
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  let first ← b.first + «from»
  let o ← firm.dispute.sums.alone b
  let sum ←
    match o with
    | none =>
      do
      let v1 ← firm.dispute.sums.Sum.factors fieldWholeInst self b «from» «to»
      let s := alloc.vec.Vec.deref v1
      firm.dispute.sums.weighed fieldWholeInst base s data shape first
    | some «at» =>
      do
      let i ← «at» + «from»
      let i1 ← «at» + «to»
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T)
          self.table { start := i, «end» := i1 }
      firm.dispute.sums.weighed fieldWholeInst base s data shape first
  fieldWholeInst.checkBigInst.WholeInst.times sum b.scale

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::add]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.add
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (sum : T)
  (block : firm.dispute.sums.Block T) (range : (Std.Usize × Std.Usize)) :
  Result T
  := do
  let i := block.wire
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      v.plan.nodes i
  let d ← store.Store.point v.store block.wire
  let b ← store.Data.is_some d
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (program.Wire × program.Public))) cache.masks i
  if b
  then
    let d1 ← store.Store.point v.store block.wire
    let t ←
      firm.dispute.sums.Sum.weigh fieldWholeInst self v block (d1, (node.ring,
        node.count)) range
    fieldWholeInst.checkBigInst.WholeInst.plus sum t
  else
    match o with
    | none =>
      let d1 ← store.Store.point v.store block.wire
      let t ←
        firm.dispute.sums.Sum.weigh fieldWholeInst self v block (d1,
          (node.ring, node.count)) range
      fieldWholeInst.checkBigInst.WholeInst.plus sum t
    | some p =>
      let (w, p1) := p
      let d1 ← store.Store.point v.store w
      let shown ←
        firm.dispute.sums.Sum.weigh fieldWholeInst self v block (d1,
          (node.ring, node.count)) range
      let t ← fieldWholeInst.checkBigInst.WholeInst.plus sum shown
      let d2 ← store.Store.public v.store p1
      let t1 ←
        firm.dispute.sums.Sum.weigh fieldWholeInst self v block (d2,
          (node.ring, node.count)) range
      fieldWholeInst.checkBigInst.WholeInst.minus t t1

/-- [seed_engine::firm::dispute::sums::last_to]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.last_to_loop.body
  (list : Slice Std.Usize) (x : Std.Usize) (low : Std.Usize) (high : Std.Usize)
  :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i ← high - low
  if i > 1#usize
  then
    let i1 ← high - low
    let i2 ← i1 / 2#usize
    let middle ← low + i2
    let i3 ← Slice.index_usize list middle
    if i3 <= x
    then ok (cont (middle, high))
    else ok (cont (low, middle))
  else ok (done low)

/-- [seed_engine::firm::dispute::sums::last_to]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.last_to_loop
  (list : Slice Std.Usize) (x : Std.Usize) (low : Std.Usize) (high : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => firm.dispute.sums.last_to_loop.body list x low1
      high1)
    (low, high)

/-- [seed_engine::firm::dispute::sums::last_to]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.last_to
  (list : Slice Std.Usize) (x : Std.Usize) : Result Std.Usize := do
  let high := Slice.len list
  firm.dispute.sums.last_to_loop list x 0#usize high

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::part]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.Sum.part_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec (firm.dispute.sums.Block T))
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec T)
  (v3 : alloc.vec.Vec (Std.Usize × T)) (t : T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache) («to» : Std.Usize) (lanes1 : Std.Usize)
  (out : T) («at» : Std.Usize) :
  Result (ControlFlow (T × Std.Usize) (T × Std.Usize))
  := do
  if («at» < «to») && («at» < lanes1)
  then
    let s2 := alloc.vec.Vec.deref v1
    let b ← firm.dispute.sums.last_to s2 «at»
    let block ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Block T)) v b
    let start ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        b
    let i1 ← start + block.count
    let «end» ← firm.dispute.sums.lower «to» i1
    let i2 ← «at» - start
    let i3 ← «end» - start
    let out1 ←
      firm.dispute.sums.Sum.add fieldWholeInst
        { blocks := v, starts := v1, table := v2, carried := v3, constant := t
        } { plan := p, store := s, rid := a, views := s1, without := i } cache
        out block (i2, i3)
    ok (cont (out1, «end»))
  else ok (done (out, «at»))

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::part]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.Sum.part_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec (firm.dispute.sums.Block T))
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec T)
  (v3 : alloc.vec.Vec (Std.Usize × T)) (t : T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (cache : firm.dispute.sums.Cache) («to» : Std.Usize) (out : T)
  («at» : Std.Usize) (lanes1 : Std.Usize) :
  Result (T × Std.Usize)
  := do
  loop
    (fun (out1, at1) => firm.dispute.sums.Sum.part_loop0.body fieldWholeInst v
      v1 v2 v3 t p s a s1 i cache «to» lanes1 out1 at1)
    (out, «at»)

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::part]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.Sum.part_loop1.body
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (v : alloc.vec.Vec (Std.Usize × T)) (p : program.Plan)
  (held : H) (lanes1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) (Option T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let i1 ← i - lanes1
    let (number, factor) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        T)) v i1
    let r ← fieldWholeInst.SMALL
    let o1 ← firm.dispute.sums.carried HeldInst held r number
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← fieldWholeInst.RING
      let b ← firm.dispute.field.Base.of p.terms r1
      let t ← fieldWholeInst.small b val
      let t1 ← fieldWholeInst.checkBigInst.WholeInst.times factor t
      let out1 ← fieldWholeInst.checkBigInst.WholeInst.plus out t1
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          T residual
      ok (done o2)

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::part]: loop 1:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.Sum.part_loop1
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × T)) (p : program.Plan) (held : H) (out : T)
  (lanes1 : Std.Usize) :
  Result (Option T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.sums.Sum.part_loop1.body fieldWholeInst
      HeldInst v p held lanes1 iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::part]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.part
  {T : Type} {H : Type} (fieldWholeInst : firm.dispute.field.Whole T) (HeldInst
  : firm.dispute.Held H) (self : firm.dispute.sums.Sum T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (held : H)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Option T)
  := do
  let out ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := alloc.vec.Vec.len self.blocks
  let lanes1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i
  let (out1, «at») ←
    firm.dispute.sums.Sum.part_loop0 fieldWholeInst self.blocks self.starts
      self.table self.carried self.constant v.plan v.store v.rid v.views
      v.without cache «to» out «from» lanes1
  firm.dispute.sums.Sum.part_loop1 fieldWholeInst HeldInst
    { start := «at», «end» := «to» } self.carried v.plan held out1 lanes1

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::len]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.len
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.blocks
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i
  let i2 := alloc.vec.Vec.len self.carried
  i1 + i2

/-- [seed_engine::firm::dispute::sums::is_given]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.is_given (op : program.Op) : Result Bool := do
  match op with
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

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::push]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.push
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (b : firm.dispute.sums.Block T) :
  Result (firm.dispute.sums.Sum T)
  := do
  let i := alloc.vec.Vec.len self.blocks
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i
  let i2 ← i1 + b.count
  let v ← alloc.vec.Vec.push self.starts i2
  let v1 ← alloc.vec.Vec.push self.blocks b
  ok { self with blocks := v1, starts := v }

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::lane]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.lane
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (wire1 : program.Wire) (first : Std.Usize)
  (scale : T) :
  Result (firm.dispute.sums.Sum T)
  := do
  firm.dispute.sums.Sum.push fieldWholeInst self
    { wire := wire1, first, count := 1#usize, scale, one := none, two := none }

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::new]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.new
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) :
  Result (firm.dispute.sums.Sum T)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  ok
    {
      blocks := (alloc.vec.Vec.new (firm.dispute.sums.Block T)),
      starts := ret,
      table := (alloc.vec.Vec.new T),
      carried := (alloc.vec.Vec.new (Std.Usize × T)),
      constant := t
    }

/-- [seed_engine::firm::dispute::sums::given]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.given_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base)
  (reads : alloc.vec.Vec (firm.dispute.Read × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (r, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.Read × Std.U32)) reads i
    match r with
    | firm.dispute.Read.Lane x l =>
      let (_, i1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.Read × Std.U32)) reads i
      let a ← firm.dispute.field.pt i1
      let t ← fieldWholeInst.small base a
      let out1 ← firm.dispute.sums.Sum.lane fieldWholeInst out x l t
      ok (cont (iter1, out1))
    | firm.dispute.Read.Carried n =>
      let (_, i1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.Read × Std.U32)) reads i
      let a ← firm.dispute.field.pt i1
      let t ← fieldWholeInst.small base a
      let v ← alloc.vec.Vec.push out.carried (n, t)
      ok (cont (iter1, { out with carried := v }))

/-- [seed_engine::firm::dispute::sums::given]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.given_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (reads : alloc.vec.Vec (firm.dispute.Read × Std.U32))
  (out : firm.dispute.sums.Sum T) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.sums.given_loop.body fieldWholeInst base
      reads iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::sums::given]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.given
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (base : firm.dispute.field.Base)
  (outer : O) (w : program.Wire) (lane : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  let p ← OuterInst.reads outer w lane
  let out ← firm.dispute.sums.Sum.new fieldWholeInst
  let (reads, constant) := p
  let i := alloc.vec.Vec.len reads
  let out1 ←
    firm.dispute.sums.given_loop fieldWholeInst
      { start := 0#usize, «end» := i } base reads out
  let a ← firm.dispute.field.pt constant
  let t ← fieldWholeInst.small base a
  ok { out1 with constant := t }

/-- [seed_engine::firm::dispute::sums::side_of]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.side_of_loop.body
  (plan : program.Plan) (w : program.Wire) (sums : Slice program.firm.Summed)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option
    program.firm.Summed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let s ← Slice.index_usize sums i
    let i1 := s.tie
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) plan.ties i1
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v 0#usize
    let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq w1 w
    if b
    then let s1 ← Slice.index_usize sums i
         ok (done (some s1))
    else ok (cont iter1)

/-- [seed_engine::firm::dispute::sums::side_of]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.side_of_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (w : program.Wire) (sums : Slice program.firm.Summed) :
  Result (Option program.firm.Summed)
  := do
  loop
    (fun iter1 => firm.dispute.sums.side_of_loop.body plan w sums iter1)
    iter

/-- [seed_engine::firm::dispute::sums::side_of]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.side_of
  (plan : program.Plan) (w : program.Wire) :
  Result (Option program.firm.Summed)
  := do
  let sums ← firm.dispute.asks.summed plan
  let i := Slice.len sums
  firm.dispute.sums.side_of_loop { start := 0#usize, «end» := i } plan w sums

/-- [seed_engine::firm::dispute::sums::from_k]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.from_k
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : Slice k.K) :
  Result (alloc.vec.Vec T)
  := do
  let v ← alloc.slice.Slice.to_vec k.K.Insts.CoreCloneClone x
  let s ← fieldWholeInst.checkBigInst.WholeInst.of (store.Data.K v)
  alloc.slice.Slice.to_vec
    fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst s

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::wire]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.wire
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (wire1 : program.Wire) (factors : Slice T) :
  Result (firm.dispute.sums.Sum T)
  := do
  let i := alloc.vec.Vec.len self.table
  let count := Slice.len factors
  let v ←
    alloc.vec.Vec.extend_from_slice
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst
      self.table factors
  let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
  firm.dispute.sums.Sum.push fieldWholeInst { self with table := v }
    {
      wire := wire1,
      first := 0#usize,
      count,
      scale := t,
      one := (some i),
      two := none
    }

/-- [seed_engine::firm::dispute::sums::from_link]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.from_link_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (parts : Slice (program.Wire × (alloc.vec.Vec k.K)))
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (w, _) ← Slice.index_usize parts i
    let (_, v) ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let v1 ← firm.dispute.sums.from_k fieldWholeInst s
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← firm.dispute.sums.Sum.wire fieldWholeInst out w s1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::sums::from_link]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.from_link_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (program.Wire × (alloc.vec.Vec k.K)))
  (out : firm.dispute.sums.Sum T) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.sums.from_link_loop.body fieldWholeInst
      parts iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::sums::from_link]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.from_link
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (parts : Slice (program.Wire × (alloc.vec.Vec k.K))) (constant : k.K) :
  Result (firm.dispute.sums.Sum T)
  := do
  let out ← firm.dispute.sums.Sum.new fieldWholeInst
  let i := Slice.len parts
  let out1 ←
    firm.dispute.sums.from_link_loop fieldWholeInst
      { start := 0#usize, «end» := i } parts out
  let s ← lift (Array.to_slice (Array.make 1#usize [ constant ]))
  let v ← firm.dispute.sums.from_k fieldWholeInst s
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v 0#usize
  ok { out1 with constant := t }

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Cache}::link]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Cache.link
  (self : firm.dispute.sums.Cache) (v : firm.dispute.sums.View) :
  Result ((Option link.trace.Trace) × firm.dispute.sums.Cache)
  := do
  let o ←
    match self.trace with
    | none =>
      match v.plan.link with
      | none => ok none
      | some link1 =>
        do
        let i ← link1.after + 3#usize
        let a ← Slice.index_usize v.views i
        let t ← link.trace.Trace.new v.plan v.rid a v.store v.without
        ok (some t)
    | some _ => ok self.trace
  let o1 ← core.option.Option.as_ref o
  ok (o1, { self with trace := o })

/-- [seed_engine::firm::dispute::sums::linked]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.linked
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (w : program.Wire) (lane : Std.Usize) :
  Result ((Option (firm.dispute.sums.Sum T)) × firm.dispute.sums.Cache)
  := do
  let (o, cache1) ← firm.dispute.sums.Cache.link cache v
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← link.trace.Trace.lane val v.plan v.store w lane
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (parts, constant) := val1
      let s := alloc.vec.Vec.deref parts
      let s1 ← firm.dispute.sums.from_link fieldWholeInst s constant
      ok (some s1, cache1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (firm.dispute.sums.Sum T) residual
      ok (o2, cache1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (firm.dispute.sums.Sum T) residual
    ok (o1, cache1)

/-- [seed_engine::firm::dispute::sums::toggle]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.toggle
  (set : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  (w : program.Wire) (lane : Std.Usize) :
  Result (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  := do
  let (b, set1) ←
    alloc.collections.btree.set.BTreeSet.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Std.Usize × Std.Usize))
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize)
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) set (w, lane)
  if b
  then ok set1
  else
    let (_, set2) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) set1 (w,
        lane)
    ok set2

/-- [seed_engine::firm::dispute::sums::toggle_pick]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.toggle_pick_loop.body
  (plan : program.Plan) («from» : Slice program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global) ×
    Std.Usize) (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
    Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some i =>
    let w ← Slice.index_usize «from» i
    let i1 ← program.Plan.count plan w
    if left < i1
    then
      let w1 ← Slice.index_usize «from» i
      let open1 ← firm.dispute.sums.toggle «open» w1 left
      ok (cont (iter1, open1, core.num.Usize.MAX))
    else
      if left != core.num.Usize.MAX
      then
        let w1 ← Slice.index_usize «from» i
        let i2 ← program.Plan.count plan w1
        let left1 ← left - i2
        ok (cont (iter1, «open», left1))
      else ok (cont (iter1, «open», left))

/-- [seed_engine::firm::dispute::sums::toggle_pick]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.toggle_pick_loop
  (iter : core.ops.range.Range Std.Usize)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (plan : program.Plan) («from» : Slice program.Wire)
  (left : Std.Usize) :
  Result (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  := do
  loop
    (fun (iter1, open1, left1) => firm.dispute.sums.toggle_pick_loop.body plan
      «from» iter1 open1 left1)
    (iter, «open», left)

/-- [seed_engine::firm::dispute::sums::toggle_pick]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.toggle_pick
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (plan : program.Plan) («from» : Slice program.Wire)
  (picked : Std.Usize) :
  Result (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  := do
  let i := Slice.len «from»
  firm.dispute.sums.toggle_pick_loop { start := 0#usize, «end» := i } «open»
    plan «from» picked

/-- [seed_engine::firm::dispute::sums::toggle_part]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.toggle_part_loop.body
  (parts : Slice (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global) ×
    Std.Usize) (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
    Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some i =>
    let (_, _, i1) ← Slice.index_usize parts i
    if left < i1
    then
      let (w, _, _) ← Slice.index_usize parts i
      let (_, i2, _) ← Slice.index_usize parts i
      let i3 ← i2 + left
      let open1 ← firm.dispute.sums.toggle «open» w i3
      ok (cont (iter1, open1, core.num.Usize.MAX))
    else
      if left != core.num.Usize.MAX
      then
        let (_, _, i2) ← Slice.index_usize parts i
        let left1 ← left - i2
        ok (cont (iter1, «open», left1))
      else ok (cont (iter1, «open», left))

/-- [seed_engine::firm::dispute::sums::toggle_part]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.toggle_part_loop
  (iter : core.ops.range.Range Std.Usize)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (parts : Slice (program.Wire × Std.Usize × Std.Usize))
  (left : Std.Usize) :
  Result (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  := do
  loop
    (fun (iter1, open1, left1) => firm.dispute.sums.toggle_part_loop.body parts
      iter1 open1 left1)
    (iter, «open», left)

/-- [seed_engine::firm::dispute::sums::toggle_part]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.toggle_part
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (parts : Slice (program.Wire × Std.Usize × Std.Usize))
  (lane : Std.Usize) :
  Result (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  := do
  let i := Slice.len parts
  firm.dispute.sums.toggle_part_loop { start := 0#usize, «end» := i } «open»
    parts lane

/-- [seed_engine::firm::dispute::sums::toggle_all]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.toggle_all_loop.body
  (parts : Slice program.Wire) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global))
    (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some i =>
    let w ← Slice.index_usize parts i
    let open1 ← firm.dispute.sums.toggle «open» w lane
    ok (cont (iter1, open1))

/-- [seed_engine::firm::dispute::sums::toggle_all]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.toggle_all_loop
  (iter : core.ops.range.Range Std.Usize)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (parts : Slice program.Wire) (lane : Std.Usize) :
  Result (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  := do
  loop
    (fun (iter1, open1) => firm.dispute.sums.toggle_all_loop.body parts lane
      iter1 open1)
    (iter, «open»)

/-- [seed_engine::firm::dispute::sums::toggle_all]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.toggle_all
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (parts : Slice program.Wire) (lane : Std.Usize) :
  Result (alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) Global)
  := do
  let i := Slice.len parts
  firm.dispute.sums.toggle_all_loop { start := 0#usize, «end» := i } «open»
    parts lane

/-- [seed_engine::firm::dispute::sums::bit]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.bit
  (store1 : store.Store) (p : program.Public) (lane : Std.Usize) :
  Result Std.U32
  := do
  let d ← store.Store.public store1 p
  let s ← store.Data.words d
  let i ← lane / 64#usize
  let i1 ← Slice.index_usize s i
  let i2 ← lane % 64#usize
  let i3 ← i1 >>> i2
  let i4 ← lift (UScalar.cast .U32 i3)
  ok (i4 &&& 1#u32)

/-- [seed_engine::firm::dispute::sums::down]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.down
  (v : firm.dispute.sums.View)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) («at» : Std.Usize) (lane : Std.Usize) :
  Result ((Option Std.U32) × (alloc.collections.btree.set.BTreeSet (Std.Usize ×
    Std.Usize) Global))
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      v.plan.nodes «at»
  match n.op with
  | program.Op.Drawn _ _ => ok (none, «open»)
  | program.Op.Second _ _ => ok (none, «open»)
  | program.Op.Low _ => ok (none, «open»)
  | program.Op.Sum parts one =>
    let s := alloc.vec.Vec.deref parts
    let open1 ← firm.dispute.sums.toggle_all «open» s lane
    let i ← lift (UScalar.cast_fromBool .U32 one)
    ok (some i, open1)
  | program.Op.Given => ok (none, «open»)
  | program.Op.OfSet _ => ok (none, «open»)
  | program.Op.Shown => ok (none, «open»)
  | program.Op.Xor a b =>
    let open1 ← firm.dispute.sums.toggle «open» a lane
    let open2 ← firm.dispute.sums.toggle open1 b lane
    ok (some 0#u32, open2)
  | program.Op.Not a =>
    let open1 ← firm.dispute.sums.toggle «open» a lane
    ok (some 1#u32, open1)
  | program.Op.And a p =>
    let i ← firm.dispute.sums.bit v.store p lane
    if i = 1#u32
    then
      let open1 ← firm.dispute.sums.toggle «open» a lane
      ok (some 0#u32, open1)
    else ok (some 0#u32, «open»)
  | program.Op.Flip a p =>
    let open1 ← firm.dispute.sums.toggle «open» a lane
    let i ← firm.dispute.sums.bit v.store p lane
    ok (some i, open1)
  | program.Op.Concat parts =>
    let s := alloc.vec.Vec.deref parts
    let open1 ← firm.dispute.sums.toggle_part «open» s lane
    ok (some 0#u32, open1)
  | program.Op.Pick «from» «by» =>
    let s := alloc.vec.Vec.deref «from»
    let d ← store.Store.public v.store «by»
    let s1 ← store.Data.residues d
    let i ← Slice.index_usize s1 lane
    let i1 ← lift (UScalar.cast .Usize i)
    let open1 ← firm.dispute.sums.toggle_pick «open» v.plan s i1
    ok (some 0#u32, open1)
  | program.Op.Zero => ok (some 0#u32, «open»)

/-- [seed_engine::firm::dispute::sums::unfold]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.unfold_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (out : firm.dispute.sums.Sum T) (constant : Std.U32) :
  Result (ControlFlow ((alloc.collections.btree.set.BTreeSet (Std.Usize ×
    Std.Usize) Global) × (firm.dispute.sums.Sum T) × Std.U32)
    ((firm.dispute.sums.Sum T) × Std.U32))
  := do
  let (o, open1) ←
    alloc.collections.btree.set.BTreeSet.pop_last core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) «open»
  match o with
  | none => ok (done (out, constant))
  | some p1 =>
    let («at», lane) := p1
    let (o1, open2) ←
      firm.dispute.sums.down
        { plan := p, store := s, rid := a, views := s1, without := i } open1
        «at» lane
    match o1 with
    | none =>
      let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
      let out1 ← firm.dispute.sums.Sum.lane fieldWholeInst out «at» lane t
      ok (cont (open2, out1, constant))
    | some bit =>
      let constant1 ← lift (constant ^^^ bit)
      ok (cont (open2, out, constant1))

/-- [seed_engine::firm::dispute::sums::unfold]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.unfold_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  («open» : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize)
  Global) (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (out : firm.dispute.sums.Sum T) (constant : Std.U32) :
  Result ((firm.dispute.sums.Sum T) × Std.U32)
  := do
  loop
    (fun (open1, out1, constant1) => firm.dispute.sums.unfold_loop.body
      fieldWholeInst p s a s1 i open1 out1 constant1)
    («open», out, constant)

/-- [seed_engine::firm::dispute::sums::unfold]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.unfold
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (w : program.Wire) (lane : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  let «open» ←
    alloc.collections.btree.set.BTreeSetTGlobal.new (Std.Usize × Std.Usize)
  let out ← firm.dispute.sums.Sum.new fieldWholeInst
  let (_, open1) ←
    alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) «open» (w,
      lane)
  let (out1, constant) ←
    firm.dispute.sums.unfold_loop fieldWholeInst open1 v.plan v.store 
      v.rid v.views v.without out 0#u32
  let i ← lift (UScalar.cast .Usize constant)
  let t ← fieldWholeInst.checkBigInst.WholeInst.node i
  ok { out1 with constant := t }

/-- [seed_engine::firm::dispute::sums::expand]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.expand
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (v : firm.dispute.sums.View)
  (cache : firm.dispute.sums.Cache) (outer : O) (w : program.Wire)
  (lane : Std.Usize) :
  Result ((Option (firm.dispute.sums.Sum T)) × firm.dispute.sums.Cache)
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      v.plan.nodes w
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  let b ← firm.dispute.sums.is_given node.op
  if b
  then
    if w >= v.plan.own_wires
    then firm.dispute.sums.linked fieldWholeInst v cache w lane
    else
      let b1 ← program.Ring.whole node.ring
      if b1
      then ok (none, cache)
      else
        let o ← firm.dispute.sums.side_of v.plan w
        match o with
        | none =>
          let s ←
            firm.dispute.sums.given fieldWholeInst OuterInst base outer w lane
          ok (some s, cache)
        | some one =>
          let out ← firm.dispute.sums.Sum.new fieldWholeInst
          let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
          let out1 ←
            firm.dispute.sums.Sum.lane fieldWholeInst out one.mu lane t
          let i := one.place
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Step) v.plan.steps i
          let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch s.public
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let d ← store.Store.public v.store val
            let s1 ← store.Data.residues d
            let i1 ← Slice.index_usize s1 lane
            let a ← firm.dispute.field.pt i1
            let t1 ← fieldWholeInst.small base a
            ok (some { out1 with constant := t1 }, cache)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let o1 ←
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                (firm.dispute.sums.Sum T) residual
            ok (o1, cache)
  else
    let b1 ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq node.ring program.Ring.Bit
    if b1
    then
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (program.Wire × program.Public))) cache.shown w
      let b2 := core.option.Option.is_none o
      if b2
      then
        let s ← firm.dispute.sums.unfold fieldWholeInst v w lane
        ok (some s, cache)
      else ok (none, cache)
    else ok (none, cache)

/-- [seed_engine::firm::dispute::sums::basic]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.basic
  (plan : program.Plan) (w : program.Wire) : Result Bool := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes w
  let «from» ←
    match n.op with
    | program.Op.Drawn _ _ => ok w
    | program.Op.Second _ _ => ok w
    | program.Op.Low a => ok a
    | program.Op.Sum _ _ => ok w
    | program.Op.Given => ok w
    | program.Op.OfSet _ => ok w
    | program.Op.Shown => ok w
    | program.Op.Xor _ _ => ok w
    | program.Op.Not _ => ok w
    | program.Op.And _ _ => ok w
    | program.Op.Flip _ _ => ok w
    | program.Op.Concat _ => ok w
    | program.Op.Pick _ _ => ok w
    | program.Op.Zero => ok w
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes «from»
  match n1.op with
  | program.Op.Drawn _ _ => ok true
  | program.Op.Second _ _ => ok false
  | program.Op.Low _ => ok false
  | program.Op.Sum _ _ => ok false
  | program.Op.Given => ok false
  | program.Op.OfSet _ => ok true
  | program.Op.Shown => ok false
  | program.Op.Xor _ _ => ok false
  | program.Op.Not _ => ok false
  | program.Op.And _ _ => ok false
  | program.Op.Flip _ _ => ok false
  | program.Op.Concat _ => ok false
  | program.Op.Pick _ _ => ok false
  | program.Op.Zero => ok false

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Value<T>}::put]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.put
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Value T) (base : firm.dispute.field.Base)
  (whole : Bool) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if whole
  then fieldWholeInst.put self.whole out
  else firm.dispute.field.Base.put base self.small out

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Sum<T>}::term]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Sum.term
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Sum T) (i : Std.Usize) :
  Result (firm.dispute.Read × T)
  := do
  let s := alloc.vec.Vec.deref self.starts
  let b ← firm.dispute.sums.last_to s i
  let i1 := alloc.vec.Vec.len self.blocks
  let lanes1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i1
  if i >= lanes1
  then
    let i2 ← i - lanes1
    let (i3, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        T)) self.carried i2
    let i4 ← i - lanes1
    let (_, t) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        T)) self.carried i4
    ok (firm.dispute.Read.Carried i3, t)
  else
    let block ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Block T)) self.blocks b
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.starts b
    let k1 ← i - i2
    let i3 ← block.first + k1
    let t ←
      firm.dispute.sums.Sum.factor fieldWholeInst self block block.scale k1
    ok (firm.dispute.Read.Lane block.wire i3, t)

/-- [seed_engine::firm::dispute::sums::{impl core::clone::Clone for seed_engine::firm::dispute::sums::View<'a>}::clone]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.View.Insts.CoreCloneClone.clone
  (self : firm.dispute.sums.View) : Result firm.dispute.sums.View := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::sums::{impl core::clone::Clone for seed_engine::firm::dispute::sums::View<'a>}]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.View.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.sums.View := {
  clone := firm.dispute.sums.View.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::sums::{impl core::marker::Copy for seed_engine::firm::dispute::sums::View<'a>}]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.View.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.sums.View := {
  cloneInst := firm.dispute.sums.View.Insts.CoreCloneClone
}

/-- [seed_engine::firm::dispute::sums::also]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.also_loop.body
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (p : program.Public)
  (iter : core.ops.range.Range Std.Usize)
  (shown : alloc.vec.Vec (Option (program.Wire × program.Public)))
  (masks : alloc.vec.Vec (Option (program.Wire × program.Public))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (program.Wire × program.Public))) × (alloc.vec.Vec (Option
    (program.Wire × program.Public)))) ((alloc.vec.Vec (Option (program.Wire ×
    program.Public))) × (alloc.vec.Vec (Option (program.Wire ×
    program.Public)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shown, masks))
  | some k1 =>
    let (mask, out) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        (program.Wire × program.Public))) shown out
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        (program.Wire × program.Public))) masks mask
    let masks1 := index_mut_back1 (some (out, p))
    let shown1 := index_mut_back (some (mask, p))
    ok (cont (iter1, shown1, masks1))

/-- [seed_engine::firm::dispute::sums::also]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.also_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (p : program.Public)
  (shown : alloc.vec.Vec (Option (program.Wire × program.Public)))
  (masks : alloc.vec.Vec (Option (program.Wire × program.Public))) :
  Result ((alloc.vec.Vec (Option (program.Wire × program.Public))) ×
    (alloc.vec.Vec (Option (program.Wire × program.Public))))
  := do
  loop
    (fun (iter1, shown1, masks1) => firm.dispute.sums.also_loop.body v p iter1
      shown1 masks1)
    (iter, shown, masks)

/-- [seed_engine::firm::dispute::sums::also]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.also
  (step : program.Step) (p : program.Public)
  (shown : alloc.vec.Vec (Option (program.Wire × program.Public)))
  (masks : alloc.vec.Vec (Option (program.Wire × program.Public))) :
  Result ((alloc.vec.Vec (Option (program.Wire × program.Public))) ×
    (alloc.vec.Vec (Option (program.Wire × program.Public))))
  := do
  let i := alloc.vec.Vec.len step.also
  firm.dispute.sums.also_loop { start := 0#usize, «end» := i } step.also p
    shown masks

/-- [seed_engine::firm::dispute::sums::place]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.place
  (line : program.Line) (by_wire : Slice (Option Std.Usize))
  (by_public : Slice (Option Std.Usize)) :
  Result (Option Std.Usize)
  := do
  match line.wire with
  | none =>
    match line.public with
    | none => ok none
    | some p => Slice.index_usize by_public p
  | some w => Slice.index_usize by_wire w

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Cache}::new]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.Cache.new_loop0.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (shown : alloc.vec.Vec (Option (program.Wire × program.Public)))
  (masks : alloc.vec.Vec (Option (program.Wire × program.Public)))
  (by_wire : alloc.vec.Vec (Option Std.Usize))
  (by_public : alloc.vec.Vec (Option Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (program.Wire × program.Public))) × (alloc.vec.Vec (Option
    (program.Wire × program.Public))) × (alloc.vec.Vec (Option Std.Usize)) ×
    (alloc.vec.Vec (Option Std.Usize))) ((alloc.vec.Vec (Option (program.Wire ×
    program.Public))) × (alloc.vec.Vec (Option (program.Wire ×
    program.Public))) × (alloc.vec.Vec (Option Std.Usize)) × (alloc.vec.Vec
    (Option Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shown, masks, by_wire, by_public))
  | some i =>
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    match step.mask with
    | none =>
      match step.public with
      | none => ok (cont (iter1, shown, masks, by_wire, by_public))
      | some p =>
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option Std.Usize)) by_public p
        let by_public1 := index_mut_back o
        ok (cont (iter1, shown, masks, by_wire, by_public1))
    | some mask =>
      match step.out with
      | none =>
        match step.public with
        | none => ok (cont (iter1, shown, masks, by_wire, by_public))
        | some p =>
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option Std.Usize)) by_public p
          let by_public1 := index_mut_back o
          ok (cont (iter1, shown, masks, by_wire, by_public1))
      | some out =>
        match step.public with
        | none => ok (cont (iter1, shown, masks, by_wire, by_public))
        | some p =>
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option (program.Wire × program.Public))) shown out
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option (program.Wire × program.Public))) masks mask
          let (_, index_mut_back2) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option Std.Usize)) by_wire out
          let shown1 := index_mut_back (some (mask, p))
          let masks1 := index_mut_back1 (some (out, p))
          let (shown2, masks2) ←
            firm.dispute.sums.also
              { step with mask := (some mask), out := (some out) } p shown1
              masks1
          let by_wire1 := index_mut_back2 o
          ok (cont (iter1, shown2, masks2, by_wire1, by_public))

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Cache}::new]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.Cache.new_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (shown : alloc.vec.Vec (Option (program.Wire × program.Public)))
  (masks : alloc.vec.Vec (Option (program.Wire × program.Public)))
  (by_wire : alloc.vec.Vec (Option Std.Usize))
  (by_public : alloc.vec.Vec (Option Std.Usize)) :
  Result ((alloc.vec.Vec (Option (program.Wire × program.Public))) ×
    (alloc.vec.Vec (Option (program.Wire × program.Public))) × (alloc.vec.Vec
    (Option Std.Usize)) × (alloc.vec.Vec (Option Std.Usize)))
  := do
  loop
    (fun (iter1, shown1, masks1, by_wire1, by_public1) =>
      firm.dispute.sums.Cache.new_loop0.body v iter1 shown1 masks1 by_wire1
      by_public1)
    (iter, shown, masks, by_wire, by_public)

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Cache}::new]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.Cache.new_loop1.body
  (v : alloc.vec.Vec program.Line) (by_wire : alloc.vec.Vec (Option Std.Usize))
  (by_public : alloc.vec.Vec (Option Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec (Option Std.Usize))
  (lines : alloc.vec.Vec (Option Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.Usize)) × (alloc.vec.Vec (Option Std.Usize))) ((alloc.vec.Vec
    (Option Std.Usize)) × (alloc.vec.Vec (Option Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, lines))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v i
    let s := alloc.vec.Vec.deref by_wire
    let s1 := alloc.vec.Vec.deref by_public
    let o1 ← firm.dispute.sums.place l s s1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) places i
    let places1 := index_mut_back o1
    let o2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) places1 i
    match o2 with
    | none => ok (cont (iter1, places1, lines))
    | some place =>
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          Std.Usize)) lines place
      let lines1 := index_mut_back1 o
      ok (cont (iter1, places1, lines1))

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Cache}::new]: loop 1:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.Cache.new_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Line)
  (by_wire : alloc.vec.Vec (Option Std.Usize))
  (by_public : alloc.vec.Vec (Option Std.Usize))
  (places : alloc.vec.Vec (Option Std.Usize))
  (lines : alloc.vec.Vec (Option Std.Usize)) :
  Result ((alloc.vec.Vec (Option Std.Usize)) × (alloc.vec.Vec (Option
    Std.Usize)))
  := do
  loop
    (fun (iter1, places1, lines1) => firm.dispute.sums.Cache.new_loop1.body v
      by_wire by_public iter1 places1 lines1)
    (iter, places, lines)

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Cache}::new]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Cache.new
  (plan : program.Plan) : Result firm.dispute.sums.Cache := do
  let i := alloc.vec.Vec.len plan.nodes
  let shown ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone (BuiltinClone
      (program.Wire × program.Public))) none i
  let i1 := alloc.vec.Vec.len plan.nodes
  let masks ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone (BuiltinClone
      (program.Wire × program.Public))) none i1
  let i2 := alloc.vec.Vec.len plan.nodes
  let by_wire ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) none i2
  let i3 := alloc.vec.Vec.len plan.publics
  let by_public ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) none i3
  let i4 := alloc.vec.Vec.len plan.steps
  let (shown1, masks1, by_wire1, by_public1) ←
    firm.dispute.sums.Cache.new_loop0 { start := 0#usize, «end» := i4 }
      plan.steps shown masks by_wire by_public
  let i5 := alloc.vec.Vec.len plan.lines
  let places ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) none i5
  let i6 := alloc.vec.Vec.len plan.steps
  let lines ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) none i6
  let i7 := alloc.vec.Vec.len plan.lines
  let (places1, lines1) ←
    firm.dispute.sums.Cache.new_loop1 { start := 0#usize, «end» := i7 }
      plan.lines by_wire1 by_public1 places lines
  ok
    {
      shown := shown1,
      masks := masks1,
      places := places1,
      lines := lines1,
      trace := none
    }

/-- Trait implementation: [seed_engine::firm::dispute::sums::{impl core::marker::Copy for seed_engine::firm::dispute::sums::Value<T>}]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.Value.Insts.CoreMarkerCopy {T : Type} (coremarkerCopyInst
  : core.marker.Copy T) : core.marker.Copy (firm.dispute.sums.Value T) := {
  cloneInst := firm.dispute.sums.Value.Insts.CoreCloneClone
    coremarkerCopyInst.cloneInst
}

/-- Trait implementation: [seed_engine::firm::dispute::sums::{impl core::default::Default for seed_engine::firm::dispute::sums::Value<T>}]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.Value.Insts.CoreDefaultDefault {T : Type}
  (coredefaultDefaultInst : core.default.Default T) : core.default.Default
  (firm.dispute.sums.Value T) := {
  default := firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst
}

/-- [seed_engine::firm::dispute::sums::planes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.sums.planes_loop.body
  (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← x >>> c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out c
    let i1 ← lift (i &&& 1#u64)
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::sums::planes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.sums.planes_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.sums.planes_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::sums::planes]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.planes
  (x : Std.U64) (m : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 m
  firm.dispute.sums.planes_loop { start := 0#usize, «end» := m } x out

/-- [seed_engine::firm::dispute::sums::{seed_engine::firm::dispute::sums::Value<T>}::data]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Value.data
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.sums.Value T) (base : firm.dispute.field.Base)
  (ring : program.Ring) :
  Result store.Data
  := do
  let b ← program.Ring.whole ring
  if b
  then
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ self.whole ] : Array T
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    fieldWholeInst.checkBigInst.WholeInst.wrap ret
  else
    let o ← firm.dispute.field.width ring
    let b1 := core.option.Option.is_some o
    if b1
    then
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) self.small
          { «end» := base.e.m }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
      ok (store.Data.Wide v)
    else
      let b2 ←
        core.cmp.PartialEq.ne.trait_default
          program.Ring.Insts.CoreCmpPartialEqRing ring program.Ring.Bit
      if b2
      then
        let i ← Array.index_usize self.small 0#usize
        let i1 ← lift (UScalar.cast .U32 i)
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U32
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.Residues ret)
      else
        let i ← Array.index_usize self.small 0#usize
        let v ← firm.dispute.sums.planes i base.e.m
        ok (store.Data.Words v)

/-- [seed_engine::firm::dispute::sums::{impl core::clone::Clone for seed_engine::firm::dispute::sums::Block<T>}::clone]:
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
def _root_.seed_engine.firm.dispute.sums.Block.Insts.CoreCloneClone.clone
  {T : Type} (corecloneCloneInst : core.clone.Clone T)
  (self : firm.dispute.sums.Block T) :
  Result (firm.dispute.sums.Block T)
  := do
  let w ← program.Wire.Insts.CoreCloneClone.clone self.wire
  let i ← lift (core.clone.impls.CloneUsize.clone self.first)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.count)
  let t ← corecloneCloneInst.clone self.scale
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneUsize
      self.one
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneUsize
      self.two
  ok { wire := w, first := i, count := i1, scale := t, one := o, two := o1 }

/-- Trait implementation: [seed_engine::firm::dispute::sums::{impl core::clone::Clone for seed_engine::firm::dispute::sums::Block<T>}]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.Block.Insts.CoreCloneClone {T : Type} (corecloneCloneInst
  : core.clone.Clone T) : core.clone.Clone (firm.dispute.sums.Block T) := {
  clone := firm.dispute.sums.Block.Insts.CoreCloneClone.clone
    corecloneCloneInst
}

/-- Trait implementation: [seed_engine::firm::dispute::sums::{impl core::marker::Copy for seed_engine::firm::dispute::sums::Block<T>}]
    Source: 'seed-engine/src/firm/dispute/sums.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.sums.Block.Insts.CoreMarkerCopy {T : Type} (coremarkerCopyInst
  : core.marker.Copy T) : core.marker.Copy (firm.dispute.sums.Block T) := {
  cloneInst := firm.dispute.sums.Block.Insts.CoreCloneClone
    coremarkerCopyInst.cloneInst
}

end seed_engine
