-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAnswer
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeFolds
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

/-- [seed_engine::firm::dispute::walk::ties::sent_sum]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.sent_sum
  (d : firm.dispute.walk.Desk) (place : Std.Usize) (me : Std.Usize)
  (j : Std.Usize) :
  Result (Option store.Data)
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      d.v.plan.steps place
  let o ← firm.dispute.asks.carrier d.v.plan place
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (loads, «at», _) := val
    let s := alloc.vec.Vec.deref loads
    let «from» ← program.firm.Plan.load_at d.v.plan s «at» me
    let v ← Slice.index_usize d.log step.round
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v j
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) loads «at»
    let i ← «from» + l.bytes
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := «from», «end» := i }
    let r ← store.Data.decode step.ring step.count s1
    core.result.Result.ok r
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      store.Data residual

/-- [seed_engine::firm::dispute::walk::ties::less_sent]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.less_sent
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (d : firm.dispute.walk.Desk) (place : Std.Usize)
  (p : (Std.Usize × Std.Usize)) (weights : Slice T) (mu : T) (own : T) :
  Result (Option T)
  := do
  let (me, j) := p
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of d.v.plan.terms r
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      d.v.plan.steps place
  let i ← step.senders >>> me
  let i1 ← lift (i &&& 1#u32)
  if i1 = 0#u32
  then ok (some own)
  else
    let o ← firm.dispute.walk.ties.sent_sum d place me j
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a := Array.repeat 8#usize 0#u64
      let a1 ← firm.dispute.field.Base.weight base step.senders me a
      let t ← fieldWholeInst.small base a1
      let mask ← fieldWholeInst.checkBigInst.WholeInst.times t mu
      let t1 ← fieldWholeInst.lanes base val step.count 0#usize weights
      let t2 ← fieldWholeInst.checkBigInst.WholeInst.minus own t1
      let t3 ← fieldWholeInst.checkBigInst.WholeInst.minus t2 mask
      ok (some t3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        T residual

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::less_sums]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.less_sums_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (a1 : Array Std.U8 64#usize)
  (s2 : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (first : Std.Usize)
  (sums : Slice program.firm.Summed) (weights : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) (own : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Bool ×
    (Slice T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (true, own))
  | some k1 =>
    let i1 := alloc.vec.Vec.len v
    let i2 ← k1 / i1
    let i3 := alloc.vec.Vec.len v
    let j ← k1 % i3
    let me ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let v1 ← Slice.index_usize claims j
    let i4 ← first + i2
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v1 i4
    let s3 ← Slice.index_usize sums i2
    let i5 := s3.place
    let v3 ← Slice.index_usize weights i2
    let s4 := alloc.vec.Vec.deref v3
    let t ← Slice.index_usize own me
    let o1 ←
      firm.dispute.walk.ties.less_sent fieldWholeInst
        {
          v := { plan := p, store := s, rid := a, views := s1, without := i },
          setup := a1,
          log := s2
        } i5 (me, j) s4 v2.whole t
    match o1 with
    | none => ok (done (false, own))
    | some x => let s5 ← Slice.update own me x
                ok (cont (iter1, s5))

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::less_sums]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.less_sums_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (a1 : Array Std.U8 64#usize)
  (s2 : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (first : Std.Usize)
  (own : Slice T) (sums : Slice program.firm.Summed)
  (weights : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Bool × (Slice T))
  := do
  loop
    (fun (iter1, own1) => firm.dispute.walk.ties.Walk.less_sums_loop.body
      fieldWholeInst v p s a s1 i a1 s2 first sums weights claims iter1 own1)
    (iter, own)

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::less_sums]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.Walk.less_sums
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (d : firm.dispute.walk.Desk)
  (p : ((Slice program.firm.Summed) × (Slice (alloc.vec.Vec T))))
  (p1 : ((Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) × Std.Usize))
  (own : Slice T) :
  Result (Bool × (Slice T))
  := do
  let (sums, weights) := p
  let (claims, first) := p1
  let i := Slice.len sums
  let i1 := alloc.vec.Vec.len self.all
  let i2 ← i * i1
  firm.dispute.walk.ties.Walk.less_sums_loop fieldWholeInst
    { start := 0#usize, «end» := i2 } self.all d.v.plan d.v.store d.v.rid
    d.v.views d.v.without d.setup d.log first own sums weights claims

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::owned]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.owned_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (parts : Slice (Std.Usize × Std.Usize))
  (constants : Slice T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) (own : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some k1 =>
    let v ← firm.dispute.walk.column fieldWholeInst claims k1
    let s := alloc.vec.Vec.deref v
    let (_, i) ← Slice.index_usize parts k1
    let t ← firm.dispute.field.Curve.value fieldWholeInst self.curve s i
    let t1 ← Slice.index_usize constants k1
    let value ← fieldWholeInst.checkBigInst.WholeInst.plus t t1
    let (i1, _) ← Slice.index_usize parts k1
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) own i1
    let t3 ← fieldWholeInst.checkBigInst.WholeInst.plus t2 value
    let (i2, _) ← Slice.index_usize parts k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) own i2
    let own1 := index_mut_back t3
    ok (cont (iter1, own1))

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::owned]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.owned_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (parts : Slice (Std.Usize × Std.Usize)) (constants : Slice T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (own : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, own1) => firm.dispute.walk.ties.Walk.owned_loop.body
      fieldWholeInst self parts constants claims iter1 own1)
    (iter, own)

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::owned]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.Walk.owned
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (n : Std.Usize)
  (parts : Slice (Std.Usize × Std.Usize)) (constants : Slice T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (alloc.vec.Vec T)
  := do
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let own ←
    alloc.vec.from_elem
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t n
  let i := Slice.len parts
  firm.dispute.walk.ties.Walk.owned_loop fieldWholeInst
    { start := 0#usize, «end» := i } self parts constants claims own

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::cut_pair]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.Walk.cut_pair
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan) (pair : Std.U32)
  (two : alloc.vec.Vec T) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let (places, before) ← firm.dispute.asks.shared plan pair
  let i ← lift (UScalar.cast .Usize pair)
  let i1 := alloc.vec.Vec.len places
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      before i1
  firm.dispute.walk.Walk.put fieldWholeInst self pair firm.dispute.asks.PAIR
    (Array.make 5#usize [ i, 0#usize, i2, 0#usize, 0#usize ])
    (firm.dispute.walk.Wait.Sum two)

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_sum]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.unfit_sum_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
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
    let b ← firm.dispute.field.Curve.fits fieldWholeInst self.curve s
    if b
    then ok (cont iter1)
    else ok (done o)

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_sum]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.unfit_sum_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.ties.Walk.unfit_sum_loop.body
      fieldWholeInst self claims iter1)
    iter

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_sum]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.unfit_sum
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (count : Std.Usize) :
  Result (Option Std.Usize)
  := do
  firm.dispute.walk.ties.Walk.unfit_sum_loop fieldWholeInst
    { start := 0#usize, «end» := count } self claims

/-- [seed_engine::firm::dispute::walk::ties::holders]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.holders
  (plan : program.Plan) : Result Std.Usize := do
  ok plan.terms.n

/-- [seed_engine::firm::dispute::walk::ties::read_pads]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.read_pads_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (all : Slice Std.Usize) (me : Std.Usize)
  (answer : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (r : firm.dispute.field.Reader) (out : alloc.vec.Vec (Option T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.field.Reader × (alloc.vec.Vec (Option T))) ((alloc.vec.Vec
    (Option T)) × firm.dispute.field.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, r))
  | some l =>
    let i ← Slice.index_usize all l
    if i != me
    then
      let i1 ← 1#u32 <<< me
      let i2 ← Slice.index_usize all l
      let i3 ← 1#u32 <<< i2
      let i4 ← lift (i1 ||| i3)
      let (v, _) ← firm.dispute.asks.shared plan i4
      let b ← alloc.vec.Vec.is_empty Global v
      if b
      then ok (cont (iter1, r, out))
      else
        let (t, r1) ← firm.dispute.field.Reader.whole fieldWholeInst r answer
        let i5 ← Slice.index_usize all l
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option T)) out i5
        let out1 := index_mut_back (some t)
        ok (cont (iter1, r1, out1))
    else ok (cont (iter1, r, out))

/-- [seed_engine::firm::dispute::walk::ties::read_pads]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.read_pads_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (all : Slice Std.Usize) (me : Std.Usize) (r : firm.dispute.field.Reader)
  (answer : Slice Std.U8) (out : alloc.vec.Vec (Option T)) :
  Result ((alloc.vec.Vec (Option T)) × firm.dispute.field.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => firm.dispute.walk.ties.read_pads_loop.body
      fieldWholeInst plan all me answer iter1 r1 out1)
    (iter, r, out)

/-- [seed_engine::firm::dispute::walk::ties::read_pads]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.read_pads
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (all : Slice Std.Usize) (me : Std.Usize)
  (r : firm.dispute.field.Reader) (answer : Slice Std.U8) :
  Result ((alloc.vec.Vec (Option T)) × firm.dispute.field.Reader)
  := do
  let i ← firm.dispute.walk.ties.holders plan
  let out ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst) none
      i
  let i1 := Slice.len all
  firm.dispute.walk.ties.read_pads_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } plan all me r answer out

/-- [seed_engine::firm::dispute::walk::ties::same_gap]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.same_gap_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (left : Slice T)
  (gap : Slice (alloc.vec.Vec T)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some s =>
    let t ← Slice.index_usize left s
    let v ← Slice.index_usize gap s
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v j
    let b ← fieldWholeInst.same t t1
    ok (cont (iter1, good && b))

/-- [seed_engine::firm::dispute::walk::ties::same_gap]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.same_gap_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (left : Slice T)
  (gap : Slice (alloc.vec.Vec T)) (j : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.dispute.walk.ties.same_gap_loop.body
      fieldWholeInst left gap j iter1 good1)
    (iter, good)

/-- [seed_engine::firm::dispute::walk::ties::same_gap]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.same_gap
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (left : Slice T)
  (gap : Slice (alloc.vec.Vec T)) (j : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len gap
  firm.dispute.walk.ties.same_gap_loop fieldWholeInst
    { start := 0#usize, «end» := i } left gap j true

/-- [seed_engine::firm::dispute::walk::ties::gap_of]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.gap_of_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (parts : Slice (Std.Usize × Std.Usize)) (constants : Slice T)
  (own : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some k1 =>
    let v ← Slice.index_usize own k1
    let t ← Slice.index_usize constants k1
    let «with» ← fieldWholeInst.checkBigInst.WholeInst.plus v.whole t
    let i := Slice.len parts
    if k1 < i
    then
      let (_, i1) ← Slice.index_usize parts k1
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) left i1
      let t2 ← fieldWholeInst.checkBigInst.WholeInst.plus t1 «with»
      let (_, i2) ← Slice.index_usize parts k1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) left
          i2
      let left1 := index_mut_back t2
      ok (cont (iter1, left1))
    else
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) left
          0#usize
      let t2 ← fieldWholeInst.checkBigInst.WholeInst.minus t1 «with»
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) left
          0#usize
      let left1 := index_mut_back t2
      ok (cont (iter1, left1))

/-- [seed_engine::firm::dispute::walk::ties::gap_of]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.gap_of_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.Usize × Std.Usize)) (constants : Slice T)
  (own : Slice (firm.dispute.sums.Value T)) (left : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, left1) => firm.dispute.walk.ties.gap_of_loop.body
      fieldWholeInst parts constants own iter1 left1)
    (iter, left)

/-- [seed_engine::firm::dispute::walk::ties::gap_of]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.gap_of
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (parts : Slice (Std.Usize × Std.Usize)) (constants : Slice T)
  (own : Slice (firm.dispute.sums.Value T)) (slots : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let left ←
    alloc.vec.from_elem
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t
      slots
  let i := Slice.len own
  firm.dispute.walk.ties.gap_of_loop fieldWholeInst
    { start := 0#usize, «end» := i } parts constants own left

/-- [seed_engine::firm::dispute::walk::ties::read_wholes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.read_wholes_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (answer : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (r : firm.dispute.field.Reader)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.field.Reader × (alloc.vec.Vec (firm.dispute.sums.Value T)))
    ((alloc.vec.Vec (firm.dispute.sums.Value T)) × firm.dispute.field.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, r))
  | some _ =>
    let (t, r1) ← firm.dispute.field.Reader.whole fieldWholeInst r answer
    let v ← firm.dispute.sums.Value.impl.whole fieldWholeInst t
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, r1, out1))

/-- [seed_engine::firm::dispute::walk::ties::read_wholes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.read_wholes_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (r : firm.dispute.field.Reader)
  (answer : Slice Std.U8) (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result ((alloc.vec.Vec (firm.dispute.sums.Value T)) ×
    firm.dispute.field.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => firm.dispute.walk.ties.read_wholes_loop.body
      fieldWholeInst answer iter1 r1 out1)
    (iter, r, out)

/-- [seed_engine::firm::dispute::walk::ties::read_wholes]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.ties.read_wholes
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (count : Std.Usize)
  (r : firm.dispute.field.Reader) (answer : Slice Std.U8) :
  Result ((alloc.vec.Vec (firm.dispute.sums.Value T)) ×
    firm.dispute.field.Reader)
  := do
  firm.dispute.walk.ties.read_wholes_loop fieldWholeInst
    { start := 0#usize, «end» := count } r answer (alloc.vec.Vec.new
    (firm.dispute.sums.Value T))

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::read_ties]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.read_ties_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec Std.Usize) (plan : program.Plan)
  (gap : Slice (alloc.vec.Vec T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (parts : Slice (Std.Usize × Std.Usize)) (constants : Slice T)
  (others : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (claims : alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (pads1 : alloc.vec.Vec (alloc.vec.Vec (Option T))) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (firm.dispute.sums.Value T))) × (alloc.vec.Vec
    (alloc.vec.Vec (Option T))) × Std.U32) ((alloc.vec.Vec (alloc.vec.Vec
    (firm.dispute.sums.Value T))) × (alloc.vec.Vec (alloc.vec.Vec (Option T)))
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claims, pads1, bad))
  | some j =>
    let me ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let r ← firm.dispute.field.Reader.new
    let o1 ← Slice.index_usize answers j
    let answer ← firm.dispute.walk.bytes o1
    let i := Slice.len constants
    let (own, r1) ←
      firm.dispute.walk.ties.read_wholes fieldWholeInst i r answer
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.Usize) v { «end» := others }
    let (v1, r2) ←
      firm.dispute.walk.ties.read_pads fieldWholeInst plan s me r1 answer
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Option T))) pads1 me
    let b ← firm.dispute.field.Reader.ends r2 answer
    let s1 := alloc.vec.Vec.deref own
    let i1 := Slice.len gap
    let v2 ← firm.dispute.walk.ties.gap_of fieldWholeInst parts constants s1 i1
    let s2 := alloc.vec.Vec.deref v2
    let b1 ← firm.dispute.walk.ties.same_gap fieldWholeInst s2 gap j
    let i2 ← lift (UScalar.cast_fromBool .U32 (¬ (b && b1)))
    let i3 ← i2 <<< me
    let bad1 ← lift (bad ||| i3)
    let claims1 ← alloc.vec.Vec.push claims own
    let pads2 := index_mut_back v1
    ok (cont (iter1, claims1, pads2, bad1))

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::read_ties]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.read_ties_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (plan : program.Plan) (gap : Slice (alloc.vec.Vec T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (parts : Slice (Std.Usize × Std.Usize)) (constants : Slice T)
  (claims : alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (pads1 : alloc.vec.Vec (alloc.vec.Vec (Option T))) (bad : Std.U32)
  (others : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T))) ×
    (alloc.vec.Vec (alloc.vec.Vec (Option T))) × Std.U32)
  := do
  loop
    (fun (iter1, claims1, pads2, bad1) =>
      firm.dispute.walk.ties.Walk.read_ties_loop.body fieldWholeInst v plan gap
      answers parts constants others iter1 claims1 pads2 bad1)
    (iter, claims, pads1, bad)

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::read_ties]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.Walk.read_ties
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan)
  (p : ((Slice (Std.Usize × Std.Usize)) × (Slice T)))
  (gap : Slice (alloc.vec.Vec T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T))) ×
    (alloc.vec.Vec (alloc.vec.Vec (Option T))) × Std.U32)
  := do
  let (parts, constants) := p
  let n ← firm.dispute.walk.ties.holders plan
  let v ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst) none
      n
  let pads1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.option.Option.Insts.CoreCloneClone
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst)) v n
  let r ← fieldWholeInst.RING
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq r program.Ring.F
  let (self1, others) ←
    if b
    then let others1 := alloc.vec.Vec.len self.all
         ok (self, others1)
    else ok (self, 0#usize)
  let i := alloc.vec.Vec.len self1.all
  firm.dispute.walk.ties.Walk.read_ties_loop fieldWholeInst
    { start := 0#usize, «end» := i } self1.all plan gap answers parts constants
    (alloc.vec.Vec.new (alloc.vec.Vec (firm.dispute.sums.Value T))) pads1 0#u32
    others

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::constant]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.Walk.constant
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (of : Array Std.Usize 3#usize) :
  Result ((Option T) × (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache)
  := do
  let (o, p, cache1) ←
    firm.dispute.asks.Public.sum fieldWholeInst OuterInst self.public v cache
      outer of
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (some val.constant, { self with «public» := p }, cache1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        T residual
    ok (o1, { self with «public» := p }, cache1)

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::constants]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.constants_loop.body
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (outer : O) (parts : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (cache : firm.dispute.sums.Cache) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache × (alloc.vec.Vec T))
    ((Option (alloc.vec.Vec T)) × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out, self, cache))
  | some k1 =>
    let (i1, _) ← Slice.index_usize parts k1
    let (_, i2) ← Slice.index_usize parts k1
    let (o1, self1, cache1) ←
      firm.dispute.walk.ties.Walk.constant fieldWholeInst OuterInst self
        { plan := p, store := s, rid := a, views := s1, without := i } cache
        outer (Array.make 3#usize [ firm.dispute.asks.GAP, i1, i2 ])
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, self1, cache1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec T) residual
      ok (done (o2, self1, cache1))

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::constants]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.Walk.constants_loop
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (iter : core.ops.range.Range Std.Usize)
  (self : firm.dispute.walk.Walk T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache) (outer : O)
  (parts : Slice (Std.Usize × Std.Usize)) (out : alloc.vec.Vec T) :
  Result ((Option (alloc.vec.Vec T)) × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  loop
    (fun (iter1, self1, cache1, out1) =>
      firm.dispute.walk.ties.Walk.constants_loop.body fieldWholeInst OuterInst
      p s a s1 i outer parts iter1 self1 cache1 out1)
    (iter, self, cache, out)

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::constants]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.Walk.constants
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (parts : Slice (Std.Usize × Std.Usize)) :
  Result ((Option (alloc.vec.Vec T)) × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  let i := Slice.len parts
  firm.dispute.walk.ties.Walk.constants_loop fieldWholeInst OuterInst
    { start := 0#usize, «end» := i } self v.plan v.store v.rid v.views
    v.without cache outer parts (alloc.vec.Vec.new T)

/-- [seed_engine::firm::dispute::walk::ties::with_pad]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.with_pad
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (own : T)
  (pad : Option T) (up : Bool) :
  Result T
  := do
  match pad with
  | none => ok own
  | some pad1 =>
    if up
    then fieldWholeInst.checkBigInst.WholeInst.plus own pad1
    else fieldWholeInst.checkBigInst.WholeInst.minus own pad1

/-- [seed_engine::firm::dispute::walk::ties::off]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.off_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (pads1 : Slice (alloc.vec.Vec (Option T))) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (own : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some k1 =>
    let i ← k1 / n
    let t ← Slice.index_usize own i
    let i1 ← k1 / n
    let v ← Slice.index_usize pads1 i1
    let i2 ← k1 % n
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option T)) v
        i2
    let i3 ← k1 / n
    let i4 ← k1 % n
    let t1 ← firm.dispute.walk.ties.with_pad fieldWholeInst t o1 (i3 < i4)
    let i5 ← k1 / n
    let s ← Slice.update own i5 t1
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::walk::ties::off]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.off_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (own : Slice T)
  (pads1 : Slice (alloc.vec.Vec (Option T))) (n : Std.Usize) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, own1) => firm.dispute.walk.ties.off_loop0.body fieldWholeInst
      pads1 n iter1 own1)
    (iter, own)

/-- [seed_engine::firm::dispute::walk::ties::off]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.off_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (own : Slice T)
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some p =>
    let t ← Slice.index_usize own p
    let b ← fieldWholeInst.is_zero t
    let i ← lift (UScalar.cast_fromBool .U32 (¬ b))
    let i1 ← i <<< p
    let bad1 ← lift (bad ||| i1)
    ok (cont (iter1, bad1))

/-- [seed_engine::firm::dispute::walk::ties::off]: loop 1:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.off_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (own : Slice T) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => firm.dispute.walk.ties.off_loop1.body fieldWholeInst
      own iter1 bad1)
    (iter, bad)

/-- [seed_engine::firm::dispute::walk::ties::off]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.off
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (own : Slice T)
  (pads1 : Slice (alloc.vec.Vec (Option T))) :
  Result (Std.U32 × (Slice T))
  := do
  let n := Slice.len own
  let i ← n * n
  let own1 ←
    firm.dispute.walk.ties.off_loop0 fieldWholeInst
      { start := 0#usize, «end» := i } own pads1 n
  let bad ←
    firm.dispute.walk.ties.off_loop1 fieldWholeInst
      { start := 0#usize, «end» := n } own1 0#u32
  ok (bad, own1)

/-- [seed_engine::firm::dispute::walk::ties::add_to]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.add_to_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (constant : T)
  (iter : core.ops.range.Range Std.Usize) (points : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let t ← Slice.index_usize points j
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.plus t constant
    let s ← Slice.update points j t1
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::walk::ties::add_to]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.add_to_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (points : Slice T) (constant : T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, points1) => firm.dispute.walk.ties.add_to_loop.body
      fieldWholeInst constant iter1 points1)
    (iter, points)

/-- [seed_engine::firm::dispute::walk::ties::add_to]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.add_to
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (points : Slice T)
  (constant : T) :
  Result (Slice T)
  := do
  let i := Slice.len points
  firm.dispute.walk.ties.add_to_loop fieldWholeInst
    { start := 0#usize, «end» := i } points constant

/-- [seed_engine::firm::dispute::walk::ties::with_constant]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.with_constant
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (k1 : Std.Usize)
  (constants : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let points ← firm.dispute.walk.column fieldWholeInst claims k1
  let i := Slice.len constants
  if k1 < i
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut points)
    let t ← Slice.index_usize constants k1
    let s1 ← firm.dispute.walk.ties.add_to fieldWholeInst s t
    ok (deref_mut_back s1)
  else ok points

/-- [seed_engine::firm::dispute::walk::ties::differ]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.differ
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (a : Option T)
  (b : Option T) :
  Result (Option (alloc.vec.Vec T))
  := do
  match a with
  | none => ok none
  | some a1 =>
    match b with
    | none => ok none
    | some b1 =>
      let b2 ← fieldWholeInst.same a1 b1
      if b2
      then ok none
      else
        let y ←
          lift (Std.Array.to_slice (Array.make 2#usize [ a1, b1 ] : Array T
            2#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (some ret)

/-- [seed_engine::firm::dispute::walk::ties::split_pair]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.split_pair_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (pads1 : Slice (alloc.vec.Vec (Option T))) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option (Std.U32 ×
    (alloc.vec.Vec T))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let a ← k1 / n
    let b ← k1 % n
    let v ← Slice.index_usize pads1 a
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option T)) v
        b
    let v1 ← Slice.index_usize pads1 b
    let o2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option T)) v1
        a
    let o3 ← firm.dispute.walk.ties.differ fieldWholeInst o1 o2
    match o3 with
    | none => ok (cont iter1)
    | some claims =>
      if a < b
      then
        let i ← 1#u32 <<< a
        let i1 ← 1#u32 <<< b
        let i2 ← lift (i ||| i1)
        ok (done (some (i2, claims)))
      else ok (cont iter1)

/-- [seed_engine::firm::dispute::walk::ties::split_pair]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.split_pair_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (pads1 : Slice (alloc.vec.Vec (Option T))) (n : Std.Usize) :
  Result (Option (Std.U32 × (alloc.vec.Vec T)))
  := do
  loop
    (fun iter1 => firm.dispute.walk.ties.split_pair_loop.body fieldWholeInst
      pads1 n iter1)
    iter

/-- [seed_engine::firm::dispute::walk::ties::split_pair]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.split_pair
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (pads1 : Slice (alloc.vec.Vec (Option T))) :
  Result (Option (Std.U32 × (alloc.vec.Vec T)))
  := do
  let n := Slice.len pads1
  let i ← n * n
  firm.dispute.walk.ties.split_pair_loop fieldWholeInst
    { start := 0#usize, «end» := i } pads1 n

/-- [seed_engine::firm::dispute::walk::ties::sums_in]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.sums_in
  (plan : program.Plan) (ring : program.Ring) :
  Result (Slice program.firm.Summed)
  := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.F
  if b
  then firm.dispute.asks.summed plan
  else Shared0Slice.Insts.CoreDefaultDefault.default program.firm.Summed

/-- [seed_engine::firm::dispute::walk::ties::weighed_reply]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.weighed_reply
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (one : program.firm.Summed) :
  Result ((Option ((alloc.vec.Vec T) × T)) × firm.dispute.sums.Cache)
  := do
  let (o, cache1) ← firm.dispute.sums.Cache.link cache v
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := one.tie
    let i1 ← program.Plan.count v.plan one.mu
    let weights ←
      firm.dispute.folds.tie_weights fieldWholeInst val i 0#usize i1
    let i2 := one.place
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v.plan.steps i2
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch s.public
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let shown ← store.Store.public v.store val1
      let r ← fieldWholeInst.RING
      let b ← firm.dispute.field.Base.of v.plan.terms r
      let i3 := alloc.vec.Vec.len weights
      let s1 := alloc.vec.Vec.deref weights
      let constant ← fieldWholeInst.lanes b shown i3 0#usize s1
      ok (some (weights, constant), cache1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o1 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec T) × T) residual
      ok (o1, cache1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec T) × T) residual
    ok (o1, cache1)

/-- [seed_engine::firm::dispute::walk::ties::sum_weights]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.ties.sum_weights_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (sums : Slice program.firm.Summed) (iter : core.ops.range.Range Std.Usize)
  (cache : firm.dispute.sums.Cache) (constants : alloc.vec.Vec T)
  (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.sums.Cache × (alloc.vec.Vec T) × (alloc.vec.Vec (alloc.vec.Vec
    T))) ((Option (alloc.vec.Vec (alloc.vec.Vec T))) × firm.dispute.sums.Cache
    × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out, cache, constants))
  | some i1 =>
    let s2 ← Slice.index_usize sums i1
    let (o1, cache1) ←
      firm.dispute.walk.ties.weighed_reply fieldWholeInst
        { plan := p, store := s, rid := a, views := s1, without := i } cache s2
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (weights, constant) := val
      let out1 ← alloc.vec.Vec.push out weights
      let constants1 ← alloc.vec.Vec.push constants constant
      ok (cont (iter1, cache1, constants1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec T)) residual
      ok (done (o2, cache1, constants))

/-- [seed_engine::firm::dispute::walk::ties::sum_weights]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.ties.sum_weights_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (cache : firm.dispute.sums.Cache)
  (sums : Slice program.firm.Summed) (constants : alloc.vec.Vec T)
  (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result ((Option (alloc.vec.Vec (alloc.vec.Vec T))) × firm.dispute.sums.Cache
    × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, cache1, constants1, out1) =>
      firm.dispute.walk.ties.sum_weights_loop.body fieldWholeInst p s a s1 i
      sums iter1 cache1 constants1 out1)
    (iter, cache, constants, out)

/-- [seed_engine::firm::dispute::walk::ties::sum_weights]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.sum_weights
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (sums : Slice program.firm.Summed) (constants : alloc.vec.Vec T) :
  Result ((Option (alloc.vec.Vec (alloc.vec.Vec T))) × firm.dispute.sums.Cache
    × (alloc.vec.Vec T))
  := do
  let i := Slice.len sums
  firm.dispute.walk.ties.sum_weights_loop fieldWholeInst
    { start := 0#usize, «end» := i } v.plan v.store v.rid v.views v.without
    cache sums constants (alloc.vec.Vec.new (alloc.vec.Vec T))

/-- [seed_engine::firm::dispute::walk::ties::{seed_engine::firm::dispute::walk::Walk<T>}::ties]:
    Source: 'seed-engine/src/firm/dispute/walk/ties.rs' -/
def _root_.seed_engine.firm.dispute.walk.ties.Walk.ties
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (d : firm.dispute.walk.Desk) (cache : firm.dispute.sums.Cache) (outer : O)
  (gap : Slice (alloc.vec.Vec T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache)
  := do
  let parts ← firm.dispute.asks.gaps fieldWholeInst d.v.plan
  let r ← fieldWholeInst.RING
  let sums ← firm.dispute.walk.ties.sums_in d.v.plan r
  let s := alloc.vec.Vec.deref parts
  let (o, self1, cache1) ←
    firm.dispute.walk.ties.Walk.constants fieldWholeInst OuterInst self 
      d.v cache outer s
  let r1 ← core.option.Option.ok_or o firm.dispute.walk.STUCK
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o1, cache2, val1) ←
      firm.dispute.walk.ties.sum_weights fieldWholeInst d.v cache1 sums val
    let r2 ← core.option.Option.ok_or o1 firm.dispute.walk.STUCK
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let s1 := alloc.vec.Vec.deref parts
      let s2 := alloc.vec.Vec.deref val1
      let (claims, pads1, bad) ←
        firm.dispute.walk.ties.Walk.read_ties fieldWholeInst self1 d.v.plan
          (s1, s2) gap answers
      let r3 ← firm.dispute.walk.named bad
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 := alloc.vec.Vec.deref claims
        let i := alloc.vec.Vec.len val1
        let o2 ←
          firm.dispute.walk.ties.Walk.unfit_sum fieldWholeInst self1 s3 i
        match o2 with
        | none =>
          let s4 := alloc.vec.Vec.deref pads1
          let o3 ← firm.dispute.walk.ties.split_pair fieldWholeInst s4
          match o3 with
          | none =>
            let s5 := alloc.vec.Vec.deref parts
            let s6 := alloc.vec.Vec.deref val1
            let s7 := alloc.vec.Vec.deref claims
            let own ←
              firm.dispute.walk.ties.Walk.owned fieldWholeInst self1
                d.v.plan.terms.n s5 s6 s7
            let s8 := alloc.vec.Vec.deref val2
            let s9 := alloc.vec.Vec.deref claims
            let i1 := alloc.vec.Vec.len parts
            let (s10, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut own)
            let (b, s11) ←
              firm.dispute.walk.ties.Walk.less_sums fieldWholeInst self1 d
                (sums, s8) (s9, i1) s10
            if b
            then
              let own1 := deref_mut_back s11
              let (s12, _) ← lift (alloc.vec.Vec.deref_mut own1)
              let s13 := alloc.vec.Vec.deref pads1
              let (i2, _) ← firm.dispute.walk.ties.off fieldWholeInst s12 s13
              let r4 ← firm.dispute.walk.named i2
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Err firm.dispute.walk.STUCK, self1,
                  cache2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    firm.dispute.Next (core.convert.FromSame firm.dispute.Next)
                    residual
                ok (r5, self1, cache2)
            else
              ok (core.result.Result.Err firm.dispute.walk.STUCK, self1,
                cache2)
          | some p =>
            let (pair, two) := p
            let (n, self2) ←
              firm.dispute.walk.ties.Walk.cut_pair fieldWholeInst self1
                d.v.plan pair two
            ok (core.result.Result.Ok n, self2, cache2)
        | some k1 =>
          let s4 := alloc.vec.Vec.deref claims
          let i1 := alloc.vec.Vec.len parts
          let s5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              T) val1 { «end» := i1 }
          let points ←
            firm.dispute.walk.ties.with_constant fieldWholeInst s4 k1 s5
          let s6 := alloc.vec.Vec.deref parts
          let a ← firm.dispute.answer.tie_sum s6 k1
          let s7 := alloc.vec.Vec.deref points
          let (n, self2, cache3) ←
            firm.dispute.walk.Walk.cut fieldWholeInst OuterInst self1 
              d.v cache2 outer a s7
          ok (core.result.Result.Ok n, self2, cache3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            firm.dispute.Next (core.convert.FromSame firm.dispute.Next)
            residual
        ok (r4, self1, cache2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
      ok (r3, self1, cache2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
    ok (r2, self1, cache1)

end seed_engine
