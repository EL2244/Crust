-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAnswer
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.SeedEngineDispute.Funs.FirmDisputeWalk
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::walk::parts::is_whole]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.is_whole
  (plan : program.Plan) (read : firm.dispute.Read) : Result Bool := do
  match read with
  | firm.dispute.Read.Lane w _ =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    let b ← program.Ring.whole n.ring
    if b
    then ok true
    else ok false
  | firm.dispute.Read.Carried _ => ok false

/-- [seed_engine::firm::dispute::walk::parts::lanes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.parts.lanes_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (sum : firm.dispute.sums.Sum T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (v1 : alloc.vec.Vec T) (v2 : alloc.vec.Vec firm.dispute.Read) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec T) × (alloc.vec.Vec firm.dispute.Read)) ((alloc.vec.Vec
    Bool) × (alloc.vec.Vec T) × (alloc.vec.Vec firm.dispute.Read)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some i =>
    let (read, factor) ← firm.dispute.sums.Sum.term fieldWholeInst sum i
    let b ← firm.dispute.walk.parts.is_whole plan read
    let v3 ← alloc.vec.Vec.push v b
    let v4 ← alloc.vec.Vec.push v1 factor
    let v5 ← alloc.vec.Vec.push v2 read
    ok (cont (iter1, v3, v4, v5))

/-- [seed_engine::firm::dispute::walk::parts::lanes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.parts.lanes_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (sum : firm.dispute.sums.Sum T) (v : alloc.vec.Vec Bool)
  (v1 : alloc.vec.Vec T) (v2 : alloc.vec.Vec firm.dispute.Read) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec T) × (alloc.vec.Vec
    firm.dispute.Read))
  := do
  loop
    (fun (iter1, v3, v4, v5) => firm.dispute.walk.parts.lanes_loop.body
      fieldWholeInst plan sum iter1 v3 v4 v5)
    (iter, v, v1, v2)

/-- [seed_engine::firm::dispute::walk::parts::lanes]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.lanes
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (sum : firm.dispute.sums.Sum T) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (firm.dispute.walk.parts.Form T)
  := do
  let (v, v1, v2) ←
    firm.dispute.walk.parts.lanes_loop fieldWholeInst
      { start := «from», «end» := «to» } plan sum (alloc.vec.Vec.new Bool)
      (alloc.vec.Vec.new T) (alloc.vec.Vec.new firm.dispute.Read)
  ok { whole := v, factors := v1, reads := v2 }

/-- [seed_engine::firm::dispute::walk::parts::range]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.range
  (ask : firm.dispute.asks.Ask) : Result (Std.Usize × Std.Usize) := do
  match ask.kind.val with
  | 3 =>
    let i ← Array.index_usize ask.n 0#usize
    let i1 ← Array.index_usize ask.n 1#usize
    ok (i, i1)
  | 7 =>
    let i ← Array.index_usize ask.n 1#usize
    let i1 ← Array.index_usize ask.n 2#usize
    ok (i, i1)
  | _ =>
    let i ← Array.index_usize ask.n 3#usize
    let i1 ← Array.index_usize ask.n 4#usize
    ok (i, i1)

/-- [seed_engine::firm::dispute::walk::parts::weighed]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.parts.weighed_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (factors : Slice T)
  (c : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (sum : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let t ← Slice.index_usize factors k1
    let v ← Slice.index_usize c k1
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times t v.whole
    let sum1 ← fieldWholeInst.checkBigInst.WholeInst.plus sum t1
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::dispute::walk::parts::weighed]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.parts.weighed_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (factors : Slice T)
  (c : Slice (firm.dispute.sums.Value T)) (sum : T) :
  Result T
  := do
  loop
    (fun (iter1, sum1) => firm.dispute.walk.parts.weighed_loop.body
      fieldWholeInst factors c iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::dispute::walk::parts::weighed]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.weighed
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (factors : Slice T)
  (c : Slice (firm.dispute.sums.Value T)) :
  Result T
  := do
  let sum ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := Slice.len c
  firm.dispute.walk.parts.weighed_loop fieldWholeInst
    { start := 0#usize, «end» := i } factors c sum

/-- [seed_engine::firm::dispute::walk::parts::false_sums]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.parts.false_sums_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (factors : Slice T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (before : Slice T) (list : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v ← Slice.index_usize claims j
    let s := alloc.vec.Vec.deref v
    let t ← firm.dispute.walk.parts.weighed fieldWholeInst factors s
    let t1 ← Slice.index_usize before j
    let b ← fieldWholeInst.same t t1
    let i ← lift (UScalar.cast_fromBool .U32 (¬ b))
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list j
    let i2 ← i <<< i1
    let bad1 ← lift (bad ||| i2)
    ok (cont (iter1, bad1))

/-- [seed_engine::firm::dispute::walk::parts::false_sums]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.parts.false_sums_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (factors : Slice T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (before : Slice T) (list : alloc.vec.Vec Std.Usize) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => firm.dispute.walk.parts.false_sums_loop.body
      fieldWholeInst factors claims before list iter1 bad1)
    (iter, bad)

/-- [seed_engine::firm::dispute::walk::parts::false_sums]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.false_sums
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (asked : Std.U32)
  (factors : Slice T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (before : Slice T) :
  Result Std.U32
  := do
  let list ← program.members asked
  let i := Slice.len claims
  firm.dispute.walk.parts.false_sums_loop fieldWholeInst
    { start := 0#usize, «end» := i } factors claims before list 0#u32

/-- [seed_engine::firm::dispute::walk::parts::open_part]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.parts.open_part_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let v ← firm.dispute.walk.column fieldWholeInst claims k1
    let s := alloc.vec.Vec.deref v
    let t ← firm.dispute.walk.total fieldWholeInst s
    let b ← fieldWholeInst.is_zero t
    if b
    then ok (cont iter1)
    else ok (done o)

/-- [seed_engine::firm::dispute::walk::parts::open_part]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.parts.open_part_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.parts.open_part_loop.body fieldWholeInst
      claims iter1)
    iter

/-- [seed_engine::firm::dispute::walk::parts::open_part]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.parts.open_part
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (count : Std.Usize) :
  Result (Option Std.Usize)
  := do
  firm.dispute.walk.parts.open_part_loop fieldWholeInst
    { start := 0#usize, «end» := count } claims

/-- [seed_engine::firm::dispute::walk::parts::split_part]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.parts.split_part_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let v ← Slice.index_usize claims 0#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v k1
    let v2 ← Slice.index_usize claims 1#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v2 k1
    let b ← fieldWholeInst.same v1.whole v3.whole
    if b
    then ok (cont iter1)
    else ok (done o)

/-- [seed_engine::firm::dispute::walk::parts::split_part]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.parts.split_part_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.parts.split_part_loop.body fieldWholeInst
      claims iter1)
    iter

/-- [seed_engine::firm::dispute::walk::parts::split_part]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.parts.split_part
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (count : Std.Usize) :
  Result (Option Std.Usize)
  := do
  firm.dispute.walk.parts.split_part_loop fieldWholeInst
    { start := 0#usize, «end» := count } claims

/-- [seed_engine::firm::dispute::walk::parts::wire_of]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.wire_of
  (reads : Slice firm.dispute.Read) (k1 : Std.Usize) :
  Result (Option program.Wire)
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
      firm.dispute.Read) reads k1
  match o with
  | none => ok none
  | some r =>
    match r with
    | firm.dispute.Read.Lane w _ => ok (some w)
    | firm.dispute.Read.Carried _ => ok none

/-- [seed_engine::firm::dispute::walk::parts::residue]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.residue
  (x : Array Std.U64 8#usize) : Result (alloc.vec.Vec Std.U8) := do
  let i ← Array.index_usize x 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  wire.put_values (alloc.vec.Vec.new Std.U8) s 23#usize

/-- [seed_engine::firm::dispute::walk::parts::shared_lane]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.parts.shared_lane_loop.body
  (i : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (k1 : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i1 ← k1 + 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      starts i1
  if i2 <= i
  then let k2 ← k1 + 1#usize
       ok (cont k2)
  else ok (done k1)

/-- [seed_engine::firm::dispute::walk::parts::shared_lane]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.parts.shared_lane_loop
  (i : Std.Usize) (starts : alloc.vec.Vec Std.Usize) (k1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun k2 => firm.dispute.walk.parts.shared_lane_loop.body i starts k2)
    k1

/-- [seed_engine::firm::dispute::walk::parts::shared_lane]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.shared_lane
  (plan : program.Plan) (pair : Std.U32) (i : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let (places, starts) ← firm.dispute.asks.shared plan pair
  let k1 ← firm.dispute.walk.parts.shared_lane_loop i starts 0#usize
  let s ← firm.dispute.asks.summed plan
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      places k1
  let s1 ← Slice.index_usize s i1
  let i2 := s1.place
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      starts k1
  let i4 ← i - i3
  ok (i2, i4)

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::form]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.Walk.form
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (count : Std.Usize) :
  Result ((Option (firm.dispute.walk.parts.Form T)) × (firm.dispute.walk.Walk
    T) × firm.dispute.sums.Cache)
  := do
  let («from», «to») ← firm.dispute.walk.parts.range self.ask
  let i ← «to» - «from»
  if (i > firm.dispute.asks.PARTS) || (self.ask.kind = firm.dispute.asks.ROWS)
  then
    let v1 ← alloc.vec.from_elem core.clone.CloneBool true count
    let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
    let v2 ←
      alloc.vec.from_elem
        fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t
        count
    ok (some
      {
        whole := v1,
        factors := v2,
        reads := (alloc.vec.Vec.new firm.dispute.Read)
      }, self, cache)
  else
    if self.ask.kind = firm.dispute.asks.PAIR
    then
      let i1 ← Array.index_usize self.ask.n 0#usize
      let i2 ← lift (UScalar.cast .U32 i1)
      let (o, cache1) ←
        firm.dispute.answer.pair_weights fieldWholeInst v cache i2 «from» «to»
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v1 ← alloc.vec.from_elem core.clone.CloneBool false count
        ok (some
          {
            whole := v1,
            factors := val,
            reads := (alloc.vec.Vec.new firm.dispute.Read)
          }, self, cache1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (firm.dispute.walk.parts.Form T) residual
        ok (o1, self, cache1)
    else
      let i1 ← Array.index_usize self.ask.n 0#usize
      let i2 ← Array.index_usize self.ask.n 1#usize
      let i3 ← Array.index_usize self.ask.n 2#usize
      let (o, p, cache1) ←
        firm.dispute.asks.Public.sum fieldWholeInst OuterInst self.public v
          cache outer (Array.make 3#usize [ i1, i2, i3 ])
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let f ←
          firm.dispute.walk.parts.lanes fieldWholeInst v.plan val «from» «to»
        ok (some f, { self with «public» := p }, cache1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (firm.dispute.walk.parts.Form T) residual
        ok (o1, { self with «public» := p }, cache1)

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_part]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.parts.Walk.unfit_part_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan)
  (reads : Slice firm.dispute.Read)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let o1 ← firm.dispute.walk.parts.wire_of reads k1
    let v ← firm.dispute.walk.column fieldWholeInst claims k1
    let s := alloc.vec.Vec.deref v
    let b ← firm.dispute.walk.Walk.fit fieldWholeInst self plan o1 s
    if b
    then ok (cont iter1)
    else ok (done o)

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_part]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.parts.Walk.unfit_part_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (plan : program.Plan) (reads : Slice firm.dispute.Read)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.parts.Walk.unfit_part_loop.body
      fieldWholeInst self plan reads claims iter1)
    iter

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_part]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.parts.Walk.unfit_part
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan)
  (reads : Slice firm.dispute.Read)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (count : Std.Usize) :
  Result (Option Std.Usize)
  := do
  firm.dispute.walk.parts.Walk.unfit_part_loop fieldWholeInst
    { start := 0#usize, «end» := count } self plan reads claims

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::after_cut]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.Walk.after_cut
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (p : ((Slice Std.Usize) × (Slice firm.dispute.Read)))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  let (ends, reads) := p
  let i := Slice.len ends
  let i1 ← i - 1#usize
  let o ←
    firm.dispute.walk.parts.Walk.unfit_part fieldWholeInst self v.plan reads
      claims i1
  match o with
  | none => ok (firm.dispute.walk.STUCK, self, cache)
  | some k1 =>
    let b ← core.slice.Slice.is_empty reads
    if b
    then
      let i2 ← Array.index_usize self.ask.n 0#usize
      let i3 ← Array.index_usize self.ask.n 1#usize
      let i4 ← Array.index_usize self.ask.n 2#usize
      let i5 ← Slice.index_usize ends k1
      let i6 ← k1 + 1#usize
      let i7 ← Slice.index_usize ends i6
      let v1 ← firm.dispute.walk.column fieldWholeInst claims k1
      let (n, self1) ←
        firm.dispute.walk.Walk.put fieldWholeInst self self.asked
          firm.dispute.asks.CUT (Array.make 5#usize [ i2, i3, i4, i5, i7 ])
          (firm.dispute.walk.Wait.Sum v1)
      ok (n, self1, cache)
    else
      let r ← Slice.index_usize reads k1
      firm.dispute.walk.Walk.descend fieldWholeInst OuterInst self v cache
        outer r (claims, k1)

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::after_rows]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.Walk.after_rows
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (ends : Slice Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let i := Slice.len ends
  let i1 ← i - 1#usize
  let o ← firm.dispute.walk.parts.open_part fieldWholeInst claims i1
  match o with
  | none => ok (firm.dispute.walk.STUCK, self)
  | some k1 =>
    let i2 ← Slice.index_usize ends k1
    let i3 ← k1 + 1#usize
    let i4 ← Slice.index_usize ends i3
    let v ← firm.dispute.walk.column fieldWholeInst claims k1
    firm.dispute.walk.Walk.rows fieldWholeInst self i2 i4 v

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::after_pair]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.Walk.after_pair
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (ends : Slice Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let i := Slice.len ends
  let i1 ← i - 1#usize
  let o ← firm.dispute.walk.parts.split_part fieldWholeInst claims i1
  match o with
  | none => ok (firm.dispute.walk.STUCK, self)
  | some k1 =>
    let pair ← Array.index_usize self.ask.n 0#usize
    let «from» ← Array.index_usize self.ask.n 1#usize
    let «to» ← Array.index_usize self.ask.n 2#usize
    let i2 ← «to» - «from»
    if i2 > firm.dispute.asks.PARTS
    then
      let v1 ← firm.dispute.walk.column fieldWholeInst claims k1
      let i3 ← Slice.index_usize ends k1
      let i4 ← k1 + 1#usize
      let i5 ← Slice.index_usize ends i4
      firm.dispute.walk.Walk.put fieldWholeInst self self.asked
        firm.dispute.asks.PAIR
        (Array.make 5#usize [ pair, i3, i5, 0#usize, 0#usize ])
        (firm.dispute.walk.Wait.Sum v1)
    else
      let i3 ← lift (UScalar.cast .U32 pair)
      let i4 ← «from» + k1
      let (place, lane) ← firm.dispute.walk.parts.shared_lane v.plan i3 i4
      let v1 ← Slice.index_usize claims 0#usize
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.sums.Value T)) v1 k1
      let v3 ← firm.dispute.walk.parts.residue v2.small
      let v4 ← Slice.index_usize claims 1#usize
      let v5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (firm.dispute.sums.Value T)) v4 k1
      let v6 ← firm.dispute.walk.parts.residue v5.small
      firm.dispute.walk.Walk.quarrel fieldWholeInst self v
        (Array.make 3#usize [ place, lane, pair ]) self.asked (v3, v6)

/-- [seed_engine::firm::dispute::walk::parts::{seed_engine::firm::dispute::walk::Walk<T>}::parts]:
    Source: 'seed-engine/src/firm/dispute/walk/parts.rs' -/
def _root_.seed_engine.firm.dispute.walk.parts.Walk.parts
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (before : Slice T) (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache)
  := do
  let («from», «to») ← firm.dispute.walk.parts.range self.ask
  let ends ← firm.dispute.asks.cuts «from» «to»
  let i := alloc.vec.Vec.len ends
  let i1 ← i - 1#usize
  let (o, self1, cache1) ←
    firm.dispute.walk.parts.Walk.form fieldWholeInst OuterInst self v cache
      outer i1
  let r ← core.option.Option.ok_or o firm.dispute.walk.STUCK
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← fieldWholeInst.RING
    let b ← firm.dispute.field.Base.of v.plan.terms r1
    let s := alloc.vec.Vec.deref val.whole
    let r2 ← firm.dispute.walk.Walk.read fieldWholeInst self1 b answers s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 := alloc.vec.Vec.deref val.factors
      let s2 := alloc.vec.Vec.deref val1
      let i2 ←
        firm.dispute.walk.parts.false_sums fieldWholeInst self1.asked s1 s2
          before
      let r3 ← firm.dispute.walk.named i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        match self1.ask.kind.val with
        | 3 =>
          let s3 := alloc.vec.Vec.deref ends
          let s4 := alloc.vec.Vec.deref val1
          let (n, self2) ←
            firm.dispute.walk.parts.Walk.after_rows fieldWholeInst self1 s3 s4
          ok (core.result.Result.Ok n, self2, cache1)
        | 7 =>
          let s3 := alloc.vec.Vec.deref ends
          let s4 := alloc.vec.Vec.deref val1
          let (n, self2) ←
            firm.dispute.walk.parts.Walk.after_pair fieldWholeInst self1 v s3
              s4
          ok (core.result.Result.Ok n, self2, cache1)
        | _ =>
          let s3 := alloc.vec.Vec.deref ends
          let s4 := alloc.vec.Vec.deref val.reads
          let s5 := alloc.vec.Vec.deref val1
          let (n, self2, cache2) ←
            firm.dispute.walk.parts.Walk.after_cut fieldWholeInst OuterInst
              self1 v cache1 outer (s3, s4) s5
          ok (core.result.Result.Ok n, self2, cache2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            firm.dispute.Next (core.convert.FromSame firm.dispute.Next)
            residual
        ok (r4, self1, cache1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
      ok (r3, self1, cache1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
    ok (r1, self1, cache1)

end seed_engine
