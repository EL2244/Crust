-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.SeedEngineDispute.Funs.LinkTrace
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::folds::ties]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.ties (plan : program.Plan) : Result Std.Usize := do
  ok (alloc.vec.Vec.len plan.ties)

/-- [seed_engine::firm::dispute::folds::summed]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.summed_loop.body
  (tie : Std.Usize) (all : Slice program.firm.Summed)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize all i
    let i1 := s.tie
    ok (cont (iter1, out || (i1 = tie)))

/-- [seed_engine::firm::dispute::folds::summed]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.summed_loop
  (iter : core.ops.range.Range Std.Usize) (tie : Std.Usize)
  (all : Slice program.firm.Summed) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.summed_loop.body tie all iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::summed]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.summed
  (plan : program.Plan) (tie : Std.Usize) : Result Bool := do
  let all ← firm.dispute.asks.summed plan
  let i := Slice.len all
  firm.dispute.folds.summed_loop { start := 0#usize, «end» := i } tie all false

/-- [seed_engine::firm::dispute::folds::direct]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.direct
  (plan : program.Plan) (tie : Std.Usize) (ring : program.Ring) :
  Result Bool
  := do
  let i ← program.Plan.modulus plan tie
  let m ← Array.index_usize program.MODULI i
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq m.check ring
  if b
  then let b1 ← firm.dispute.folds.summed plan tie
       ok (¬ b1)
  else ok false

/-- [seed_engine::firm::dispute::folds::owners]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.owners_loop.body
  (v : alloc.vec.Vec program.Numbers) (tie : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v i
    match n.factors with
    | program.Factors.Direct t _ =>
      if t = tie
      then
        let n1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Numbers) v i
        let i1 ← 1#u32 <<< n1.owner
        let out1 ← lift (out ||| i1)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    | program.Factors.Given _ => ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::folds::owners]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.owners_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (tie : Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.owners_loop.body v tie iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::owners]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.owners
  (plan : program.Plan) (tie : Std.Usize) : Result Std.U32 := do
  let i := alloc.vec.Vec.len plan.numbers
  firm.dispute.folds.owners_loop { start := 0#usize, «end» := i } plan.numbers
    tie 0#u32

/-- [seed_engine::firm::dispute::folds::negate]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.negate_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let t ←
      fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let t1 ← Slice.index_usize x l
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.minus t t1
    let s ← Slice.update x l t2
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::folds::negate]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.negate_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, x1) => firm.dispute.folds.negate_loop.body fieldWholeInst
      iter1 x1)
    (iter, x)

/-- [seed_engine::firm::dispute::folds::negate]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.negate
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len x
  firm.dispute.folds.negate_loop fieldWholeInst
    { start := 0#usize, «end» := i } x

/-- [seed_engine::firm::dispute::folds::tie_weights]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.tie_weights_loop0_loop0.body
  (weights : Slice (alloc.vec.Vec Std.U32)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some t =>
    let v ← Slice.index_usize weights t
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
    let column1 ← alloc.vec.Vec.push column i
    ok (cont (iter1, column1))

/-- [seed_engine::firm::dispute::folds::tie_weights]: loop 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.tie_weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, column1) => firm.dispute.folds.tie_weights_loop0_loop0.body
      weights l iter1 column1)
    (iter, column)

/-- [seed_engine::firm::dispute::folds::tie_weights]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.tie_weights_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (weights : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T)
  (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let column1 ← alloc.vec.Vec.clear Global column
    let i := Slice.len weights
    let column2 ←
      firm.dispute.folds.tie_weights_loop0_loop0
        { start := 0#usize, «end» := i } weights column1 l
    let s := alloc.vec.Vec.deref column2
    let t ← fieldWholeInst.along s
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1, column2))

/-- [seed_engine::firm::dispute::folds::tie_weights]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.tie_weights_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec T)
  (column : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1, column1) => firm.dispute.folds.tie_weights_loop0.body
      fieldWholeInst weights iter1 out1 column1)
    (iter, out, column)

/-- [seed_engine::firm::dispute::folds::tie_weights]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.tie_weights
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (trace : link.trace.Trace) (tie : Std.Usize) («from» : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let weights ← link.trace.Trace.weights trace tie
  let out := alloc.vec.Vec.with_capacity T count
  let i ← «from» + count
  firm.dispute.folds.tie_weights_loop0 fieldWholeInst
    { start := «from», «end» := i } weights out (alloc.vec.Vec.new Std.U32)

/-- [seed_engine::firm::dispute::folds::add_tie]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_tie_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (trace : link.trace.Trace) (tie : Std.Usize)
  (slot : Std.Usize) (sides : Slice program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T) × Std.Usize) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let w ← Slice.index_usize sides k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    let out1 ←
      if n.slot = slot
      then
        do
        let w1 ← Slice.index_usize sides k1
        let i ← program.Plan.count plan w1
        let factors ←
          firm.dispute.folds.tie_weights fieldWholeInst trace tie «at» i
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut factors)
        let s1 ← firm.dispute.folds.negate fieldWholeInst s
        let w2 ← Slice.index_usize sides k1
        let factors1 := deref_mut_back s1
        let s2 := alloc.vec.Vec.deref factors1
        firm.dispute.sums.Sum.wire fieldWholeInst out w2 s2
      else ok out
    let w1 ← Slice.index_usize sides k1
    let i ← program.Plan.count plan w1
    let at1 ← «at» + i
    ok (cont (iter1, out1, at1))

/-- [seed_engine::firm::dispute::folds::add_tie]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_tie_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (plan : program.Plan) (trace : link.trace.Trace) (tie : Std.Usize)
  (slot : Std.Usize) (sides : Slice program.Wire) («at» : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1, at1) => firm.dispute.folds.add_tie_loop.body
      fieldWholeInst plan trace tie slot sides iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::firm::dispute::folds::add_tie]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_tie
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (plan : program.Plan)
  (trace : link.trace.Trace) (p : (Std.Usize × (Slice program.Wire)))
  (slot : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  let (tie, sides) := p
  let i := Slice.len sides
  firm.dispute.folds.add_tie_loop fieldWholeInst
    { start := 0#usize, «end» := i } out plan trace tie slot sides 0#usize

/-- [seed_engine::firm::dispute::folds::add_sums]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_sums_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some t =>
    let t1 ← fieldWholeInst.power t
    let powers1 ← alloc.vec.Vec.push powers t1
    ok (cont (iter1, powers1))

/-- [seed_engine::firm::dispute::folds::add_sums]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_sums_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, powers1) => firm.dispute.folds.add_sums_loop.body
      fieldWholeInst iter1 powers1)
    (iter, powers)

/-- [seed_engine::firm::dispute::folds::add_sums]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_sums
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (v : firm.dispute.sums.View)
  (sums : program.Sums) :
  Result (firm.dispute.sums.Sum T)
  := do
  let i ← program.Plan.count v.plan sums.nu
  let powers ←
    firm.dispute.folds.add_sums_loop fieldWholeInst
      { start := 0#usize, «end» := i } (alloc.vec.Vec.new T)
  let s := alloc.vec.Vec.deref powers
  let out1 ← firm.dispute.sums.Sum.wire fieldWholeInst out sums.nu s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      v.plan.steps sums.gaps
  match s1.public with
  | none => ok out1
  | some e =>
    let d ← store.Store.public v.store e
    let s2 ← store.Data.residues d
    let t ← fieldWholeInst.along s2
    ok { out1 with constant := t }

/-- [seed_engine::firm::dispute::folds::add_dealer]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_dealer_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (v : alloc.vec.Vec program.Sums) (iter : core.ops.range.Range Std.Usize)
  (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        v k1
    let r ← fieldWholeInst.RING
    let m ← Array.index_usize program.MODULI s2.modulus
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq m.check r
    if b
    then
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Sums) v k1
      let out1 ←
        firm.dispute.folds.add_sums fieldWholeInst out
          { plan := p, store := s, rid := a, views := s1, without := i } s3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::folds::add_dealer]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_dealer_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (v : alloc.vec.Vec program.Sums) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.add_dealer_loop.body
      fieldWholeInst p s a s1 i v iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::add_dealer]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_dealer
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (v : firm.dispute.sums.View)
  (dealer : program.Dealer) :
  Result (firm.dispute.sums.Sum T)
  := do
  let i := alloc.vec.Vec.len dealer.sums
  firm.dispute.folds.add_dealer_loop fieldWholeInst
    { start := 0#usize, «end» := i } out v.plan v.store v.rid v.views 
    v.without dealer.sums

/-- [seed_engine::firm::dispute::folds::dealers]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.dealers
  (plan : program.Plan) : Result (Slice program.Dealer) := do
  match plan.link with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default program.Dealer
  | some link1 => ok (alloc.vec.Vec.deref link1.dealers)

/-- [seed_engine::firm::dispute::folds::gap]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.gap_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (owner : Std.Usize)
  (slot : Std.Usize) (all : Slice program.Dealer)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let d ← Slice.index_usize all p
    if (d.owner = owner) && (slot = 0#usize)
    then
      let d1 ← Slice.index_usize all p
      let out1 ←
        firm.dispute.folds.add_dealer fieldWholeInst out
          { plan, store := s, rid := a, views := s1, without := i } d1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::folds::gap]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.gap_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (owner : Std.Usize)
  (slot : Std.Usize) (all : Slice program.Dealer)
  (out : firm.dispute.sums.Sum T) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.gap_loop0.body fieldWholeInst plan
      s a s1 i owner slot all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::gap]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.gap_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (trace : link.trace.Trace) (owner : Std.Usize) (slot : Std.Usize)
  (plan : program.Plan) (iter : core.ops.range.Range Std.Usize)
  (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ← fieldWholeInst.RING
    let b ← firm.dispute.folds.direct plan i r
    if b
    then
      let i1 ← firm.dispute.folds.owners plan i
      let i2 ← 1#u32 <<< owner
      if i1 = i2
      then
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec program.Wire)) plan.ties i
        let s := alloc.vec.Vec.deref v
        let out1 ←
          firm.dispute.folds.add_tie fieldWholeInst out plan trace (i, s) slot
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::folds::gap]: loop 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.gap_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (trace : link.trace.Trace)
  (owner : Std.Usize) (slot : Std.Usize) (plan : program.Plan)
  (out : firm.dispute.sums.Sum T) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.gap_loop1.body fieldWholeInst
      trace owner slot plan iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::gap]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.gap
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (trace : link.trace.Trace) (owner : Std.Usize)
  (slot : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  let all ← firm.dispute.folds.dealers v.plan
  let out ← firm.dispute.sums.Sum.new fieldWholeInst
  let i := Slice.len all
  let out1 ←
    firm.dispute.folds.gap_loop0 fieldWholeInst
      { start := 0#usize, «end» := i } v.plan v.store v.rid v.views v.without
      owner slot all out
  let i1 ← firm.dispute.folds.ties v.plan
  firm.dispute.folds.gap_loop1 fieldWholeInst { start := 0#usize, «end» := i1 }
    trace owner slot v.plan out1

/-- [seed_engine::firm::dispute::folds::add_blocks]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_blocks_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (blocks : Slice (firm.dispute.sums.Block T))
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let b1 ← Slice.index_usize blocks b
    let out1 ← firm.dispute.sums.Sum.push fieldWholeInst out b1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::folds::add_blocks]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_blocks_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (blocks : Slice (firm.dispute.sums.Block T)) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.add_blocks_loop.body
      fieldWholeInst blocks iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::add_blocks]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_blocks
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (blocks : Slice (firm.dispute.sums.Block T))
  :
  Result (firm.dispute.sums.Sum T)
  := do
  let i := Slice.len blocks
  firm.dispute.folds.add_blocks_loop fieldWholeInst
    { start := 0#usize, «end» := i } out blocks

/-- [seed_engine::firm::dispute::folds::group]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.group
  (count : Std.Usize) (pack : Std.Usize) (g : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let first ← pack * g
  let i ← count - first
  if i < pack
  then let pack1 ← count - first
       ok (first, pack1)
  else ok (first, pack)

/-- [seed_engine::firm::dispute::folds::group_blocks]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.group_blocks_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (lanes1 : Std.Usize)
  (wire1 : program.Wire) (sign : T) (w : Slice T)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec (firm.dispute.sums.Block T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Block T))) (alloc.vec.Vec (firm.dispute.sums.Block T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some g =>
    let i ← fieldWholeInst.checkBigInst.PACK
    let p ← firm.dispute.folds.group lanes1 i g
    let t ← Slice.index_usize w g
    let scale ← fieldWholeInst.checkBigInst.WholeInst.times sign t
    let (first, count) := p
    let blocks1 ←
      alloc.vec.Vec.push blocks
        ({
           wire := wire1,
           first,
           count,
           scale,
           one := (some 0#usize),
           two := none
         } : firm.dispute.sums.Block T)
    ok (cont (iter1, blocks1))

/-- [seed_engine::firm::dispute::folds::group_blocks]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.group_blocks_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (lanes1 : Std.Usize)
  (wire1 : program.Wire) (sign : T) (w : Slice T)
  (blocks : alloc.vec.Vec (firm.dispute.sums.Block T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Block T))
  := do
  loop
    (fun (iter1, blocks1) => firm.dispute.folds.group_blocks_loop.body
      fieldWholeInst lanes1 wire1 sign w iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::firm::dispute::folds::group_blocks]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.group_blocks
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (lanes1 : Std.Usize)
  (wire1 : program.Wire) (sign : T) (w : Slice T) :
  Result (alloc.vec.Vec (firm.dispute.sums.Block T))
  := do
  let i ← fieldWholeInst.checkBigInst.PACK
  let i1 ← core.num.Usize.div_ceil lanes1 i
  firm.dispute.folds.group_blocks_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } lanes1 wire1 sign w (alloc.vec.Vec.new
    (firm.dispute.sums.Block T))

/-- [seed_engine::firm::dispute::folds::dot_blocks]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.dot_blocks_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (wire1 : program.Wire) (sign : T) («at» : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (own : program.View)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec (firm.dispute.sums.Block T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Block T))) (alloc.vec.Vec (firm.dispute.sums.Block T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some n =>
    let r ← n / i2
    let c ← n % i2
    let i3 ← i1 * i2
    let o1 ← program.View.entry own c r i3
    let i4 ← lift (core.option.Option.unwrap_or o1 0#usize)
    let first ← i4 * i
    let t ← fieldWholeInst.power c
    let scale ← fieldWholeInst.checkBigInst.WholeInst.times sign t
    let i5 ← r * i
    let i6 ← «at» + i5
    let blocks1 ←
      alloc.vec.Vec.push blocks
        ({
           wire := wire1,
           first,
           count := i,
           scale,
           one := (some i6),
           two := none
         } : firm.dispute.sums.Block T)
    ok (cont (iter1, blocks1))

/-- [seed_engine::firm::dispute::folds::dot_blocks]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.dot_blocks_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (wire1 : program.Wire) (sign : T)
  («at» : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (own : program.View) (blocks : alloc.vec.Vec (firm.dispute.sums.Block T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Block T))
  := do
  loop
    (fun (iter1, blocks1) => firm.dispute.folds.dot_blocks_loop.body
      fieldWholeInst wire1 sign «at» i i1 i2 own iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::firm::dispute::folds::dot_blocks]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.dot_blocks
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (d : program.Dot)
  (wire1 : program.Wire) (sign : T) («at» : Std.Usize) :
  Result (alloc.vec.Vec (firm.dispute.sums.Block T))
  := do
  let i ← fieldWholeInst.checkBigInst.PACK
  let (d1, own) ← program.Dot.checked d i
  let i1 ← d1.rows * d1.cols
  firm.dispute.folds.dot_blocks_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } wire1 sign «at» d1.outer d1.rows 
    d1.cols own (alloc.vec.Vec.new (firm.dispute.sums.Block T))

/-- [seed_engine::firm::dispute::folds::blocks]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.blocks
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (line : program.Line) (wire1 : program.Wire) (sign : T)
  (p : ((Slice T) × Std.Usize)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Block T))
  := do
  let (w, «at») := p
  let b ← program.Ring.whole line.ring
  if b
  then
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [
           {
             wire := wire1,
             first := 0#usize,
             count := line.count,
             scale := sign,
             one := (some «at»),
             two := none
           }
           ] : Array (firm.dispute.sums.Block T) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  else
    match line.dot with
    | none =>
      firm.dispute.folds.group_blocks fieldWholeInst line.count wire1 sign w
    | some d => firm.dispute.folds.dot_blocks fieldWholeInst d wire1 sign «at»

/-- [seed_engine::firm::dispute::folds::add_parts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_parts_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (slot : Std.Usize) (minus : T) (s : Slice T)
  (i : Std.Usize) (line : program.Line) (parts : Slice program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let w ← Slice.index_usize parts k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    if n.slot = slot
    then
      let w1 ← Slice.index_usize parts k1
      let v ← firm.dispute.folds.blocks fieldWholeInst line w1 minus (s, i)
      let s1 := alloc.vec.Vec.deref v
      let out1 ← firm.dispute.folds.add_blocks fieldWholeInst out s1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::folds::add_parts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_parts_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (plan : program.Plan) (slot : Std.Usize) (minus : T) (s : Slice T)
  (i : Std.Usize) (line : program.Line) (parts : Slice program.Wire) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.add_parts_loop.body fieldWholeInst
      plan slot minus s i line parts iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::add_parts]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_parts
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (plan : program.Plan)
  (p : (program.Line × (Slice program.Wire))) (p1 : (Std.Usize × T))
  (w : ((Slice T) × Std.Usize)) :
  Result (firm.dispute.sums.Sum T)
  := do
  let (line, parts) := p
  let (s, i) := w
  let (slot, minus) := p1
  let i1 := Slice.len parts
  firm.dispute.folds.add_parts_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } out plan slot minus s i line parts

/-- [seed_engine::firm::dispute::folds::across]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.across
  (line : program.Line) : Result (Option program.Wire) := do
  let b := core.option.Option.is_none line.slot
  if b
  then ok line.form.linear
  else ok none

/-- [seed_engine::firm::dispute::folds::add_reply]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_reply_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (line : program.Line)
  (p1 : program.Public) (blocks : Slice (firm.dispute.sums.Block T))
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let b1 ← Slice.index_usize blocks b
    let b2 ← Slice.index_usize blocks b
    let d ← store.Store.public s p1
    let t ←
      firm.dispute.sums.Sum.weigh fieldWholeInst out
        { plan := p, store := s, rid := a, views := s1, without := i } b2 (d,
        (line.ring, line.count)) (0#usize, b1.count)
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.plus out.constant t
    ok (cont (iter1, { out with constant := t1 }))

/-- [seed_engine::firm::dispute::folds::add_reply]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_reply_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (line : program.Line)
  (p1 : program.Public) (blocks : Slice (firm.dispute.sums.Block T)) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.add_reply_loop.body fieldWholeInst
      p s a s1 i line p1 blocks iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::add_reply]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_reply
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (v : firm.dispute.sums.View)
  (line : program.Line) (p : program.Public)
  (blocks : Slice (firm.dispute.sums.Block T)) :
  Result (firm.dispute.sums.Sum T)
  := do
  let i := Slice.len blocks
  firm.dispute.folds.add_reply_loop fieldWholeInst
    { start := 0#usize, «end» := i } out v.plan v.store v.rid v.views 
    v.without line p blocks

/-- [seed_engine::firm::dispute::folds::add_own]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_own
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (v : firm.dispute.sums.View)
  (line : program.Line) (minus : T) (w : ((Slice T) × Std.Usize)) :
  Result (firm.dispute.sums.Sum T)
  := do
  let (out1, o) ←
    match line.form.linear with
    | none => ok (out, none)
    | some a =>
      do
      let v1 ← firm.dispute.folds.blocks fieldWholeInst line a minus w
      let s := alloc.vec.Vec.deref v1
      let out2 ← firm.dispute.folds.add_blocks fieldWholeInst out s
      ok (out2, line.form.linear)
  let (out2, o1) ←
    match line.wire with
    | none => ok (out1, none)
    | some a =>
      do
      let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
      let v1 ←
        firm.dispute.folds.blocks fieldWholeInst
          { line with form := { line.form with linear := o } } a t w
      let s := alloc.vec.Vec.deref v1
      let out3 ← firm.dispute.folds.add_blocks fieldWholeInst out1 s
      ok (out3, line.wire)
  match line.public with
  | none => ok out2
  | some p =>
    let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
    let v1 ←
      firm.dispute.folds.blocks fieldWholeInst
        { line with form := { line.form with linear := o }, wire := o1 }
        core.num.Usize.MAX t w
    let s := alloc.vec.Vec.deref v1
    firm.dispute.folds.add_reply fieldWholeInst out2 v
      { line with form := { line.form with linear := o }, wire := o1 } p s

/-- [seed_engine::firm::dispute::folds::add_line]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_line
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (v : firm.dispute.sums.View)
  (line : program.Line) (p : (Std.Usize × T)) (w : ((Slice T) × Std.Usize)) :
  Result (firm.dispute.sums.Sum T)
  := do
  let (s, _) := w
  let (slot, minus) := p
  let o ← firm.dispute.folds.across line
  match o with
  | none =>
    let s1 := alloc.vec.Vec.deref line.parts
    let out1 ←
      firm.dispute.folds.add_parts fieldWholeInst out v.plan (line, s1) p w
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        core.cmp.PartialEqUsize line.slot (some slot)
    if b
    then firm.dispute.folds.add_own fieldWholeInst out1 v line minus w
    else ok out1
  | some a =>
    let t ← Slice.index_usize s 0#usize
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times minus t
    firm.dispute.sums.Sum.lane fieldWholeInst out a slot t1

/-- [seed_engine::firm::dispute::folds::claim]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.claim_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← fieldWholeInst.power i
    let v ← alloc.vec.Vec.push out.table t
    ok (cont (iter1, { out with table := v }))

/-- [seed_engine::firm::dispute::folds::claim]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.claim_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.claim_loop0.body fieldWholeInst
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::claim]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.claim_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec T) (slot : Std.Usize) (minus : T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i1
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        p.lines i2
    let start ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i1
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v2
        { start }
    let i3 ← fieldWholeInst.checkBigInst.PACK
    let i4 ← i3 + start
    let out1 ←
      firm.dispute.folds.add_line fieldWholeInst out
        { plan := p, store := s, rid := a, views := s1, without := i } line
        (slot, minus) (s2, i4)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::folds::claim]: loop 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.claim_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec T) (slot : Std.Usize) (out : firm.dispute.sums.Sum T)
  (minus : T) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.claim_loop1.body fieldWholeInst p
      s a s1 i v v1 v2 slot minus iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::claim]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.claim
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (rows : firm.dispute.rows.Rows T)
  (slot : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  let out ← firm.dispute.sums.Sum.new fieldWholeInst
  let t ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let t1 ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
  let minus ← fieldWholeInst.checkBigInst.WholeInst.minus t t1
  let i ← fieldWholeInst.checkBigInst.PACK
  let out1 ←
    firm.dispute.folds.claim_loop0 fieldWholeInst
      { start := 0#usize, «end» := i } out
  let s := alloc.vec.Vec.deref rows.weights
  let v1 ←
    alloc.vec.Vec.extend_from_slice
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst
      out1.table s
  let i1 := alloc.vec.Vec.len rows.lines
  firm.dispute.folds.claim_loop1 fieldWholeInst
    { start := 0#usize, «end» := i1 } v.plan v.store v.rid v.views v.without
    rows.lines rows.starts rows.weights slot { out1 with table := v1 } minus

/-- [seed_engine::firm::dispute::folds::add_dot]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_dot_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (i : Std.Usize) (i1 : Std.Usize) (weights : Std.Usize)
  (next : Std.Usize) (left : Bool) (view : program.View)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let r ← k1 / i1
    let b ← k1 % i1
    let i2 ← program.Plan.count plan view.wire
    let i3 ← i2 / i
    let o1 ← program.View.entry view r b i3
    match o1 with
    | none => ok (cont (iter1, out))
    | some e =>
      let scale ←
        if left
        then fieldWholeInst.checkBigInst.WholeInst.node 1#usize
        else fieldWholeInst.power r
      let two ←
        if left
        then do
             let i4 ← r * i
             let i5 ← weights + i4
             ok (some i5)
        else ok none
      let first ← e * i
      let i4 ← b * i
      let i5 ← next + i4
      let out1 ←
        firm.dispute.sums.Sum.push fieldWholeInst out
          { wire := view.wire, first, count := i, scale, one := (some i5), two
          }
      ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::folds::add_dot]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_dot_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (plan : program.Plan) (i : Std.Usize) (i1 : Std.Usize) (weights : Std.Usize)
  (next : Std.Usize) (left : Bool) (view : program.View) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.add_dot_loop.body fieldWholeInst
      plan i i1 weights next left view iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::add_dot]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_dot
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T) (plan : program.Plan) (d : program.Dot)
  (p : (Std.Usize × Bool)) (next : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  let (weights, left) := p
  let (view, count) ←
    if left
    then ok (d.left, d.rows)
    else ok (d.right, d.cols)
  let i ← count * d.inner
  firm.dispute.folds.add_dot_loop fieldWholeInst
    { start := 0#usize, «end» := i } out plan d.outer d.inner weights next left
    view

/-- [seed_engine::firm::dispute::folds::on_left]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.on_left
  (left : Bool) («at» : Std.Usize) : Result (Option Std.Usize) := do
  if left
  then ok (some «at»)
  else ok none

/-- [seed_engine::firm::dispute::folds::scale_of]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.scale_of
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (near : Slice (alloc.vec.Vec T)) (shape : firm.dispute.folds.Shape)
  (entry : Std.Usize) :
  Result T
  := do
  let v ← Slice.index_usize near 0#usize
  let i ← entry / shape.size
  let scale ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
  if shape.early = 2#usize
  then
    let v1 ← Slice.index_usize near 1#usize
    let i1 ← entry % shape.size
    let i2 ← i1 / shape.kept
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v1 i2
    fieldWholeInst.checkBigInst.WholeInst.times scale t
  else ok scale

/-- [seed_engine::firm::dispute::folds::add_groups]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_groups_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (wire1 : program.Wire) (lanes1 : Std.Usize) (entry : Std.Usize)
  (near : Slice (alloc.vec.Vec T)) (shape : firm.dispute.folds.Shape)
  (w : Slice T) (left : Bool) (iter : core.ops.range.Range Std.Usize)
  (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← fieldWholeInst.checkBigInst.PACK
    let p ← firm.dispute.folds.group lanes1 i g
    let i1 ← entry + g
    let scale ← firm.dispute.folds.scale_of fieldWholeInst near shape i1
    let (first, count) := p
    let scale1 ←
      if left
      then
        do
        let t ← Slice.index_usize w g
        fieldWholeInst.checkBigInst.WholeInst.times scale t
      else ok scale
    let i2 ← entry + g
    let i3 ← i2 % shape.size
    let i4 ← i3 % shape.kept
    let i5 ← fieldWholeInst.checkBigInst.PACK
    let i6 ← i5 * i4
    let out1 ←
      firm.dispute.sums.Sum.push fieldWholeInst out
        {
          wire := wire1,
          first,
          count,
          scale := scale1,
          one := (some i6),
          two := none
        }
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::folds::add_groups]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_groups_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (wire1 : program.Wire) (lanes1 : Std.Usize) (entry : Std.Usize)
  (near : Slice (alloc.vec.Vec T)) (shape : firm.dispute.folds.Shape)
  (w : Slice T) (left : Bool) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.add_groups_loop.body
      fieldWholeInst wire1 lanes1 entry near shape w left iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::add_groups]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_groups
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T)
  (p : ((Slice (alloc.vec.Vec T)) × firm.dispute.folds.Shape))
  (p1 : (program.Wire × Std.Usize)) (p2 : ((Slice T) × Bool))
  (entry : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  let (near, shape) := p
  let (w, left) := p2
  let (wire1, lanes1) := p1
  let i ← fieldWholeInst.checkBigInst.PACK
  let i1 ← core.num.Usize.div_ceil lanes1 i
  firm.dispute.folds.add_groups_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } out wire1 lanes1 entry near shape w left

/-- [seed_engine::firm::dispute::folds::add_products]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.add_products_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (shape : firm.dispute.folds.Shape) (r : program.Ring) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (weights : Std.Usize)
  (near : Slice (alloc.vec.Vec T)) (w : Slice T) (left : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  («at» : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T) × (Array Std.Usize 2#usize))
    ((firm.dispute.sums.Sum T) × (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let wire1 ← if left
                then ok a
                else ok b
    let b1 ← program.Ring.whole r
    if b1
    then
      let scale ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
      let two ← firm.dispute.folds.on_left left weights
      let i ← Array.index_usize «at» 1#usize
      let out1 ←
        firm.dispute.sums.Sum.push fieldWholeInst out
          { wire := wire1, first := 0#usize, count, scale, one := (some i), two
          }
      let i1 ← Array.index_usize «at» 1#usize
      let i2 ← i1 + count
      let a1 ← Array.update «at» 1#usize i2
      ok (cont (iter1, out1, a1))
    else
      let i ← Array.index_usize «at» 0#usize
      let out1 ←
        firm.dispute.folds.add_groups fieldWholeInst out (near, shape) (wire1,
          count) (w, left) i
      let i1 ← fieldWholeInst.checkBigInst.PACK
      let i2 ← core.num.Usize.div_ceil count i1
      let i3 ← Array.index_usize «at» 0#usize
      let i4 ← i3 + i2
      let a1 ← Array.update «at» 0#usize i4
      ok (cont (iter1, out1, a1))

/-- [seed_engine::firm::dispute::folds::add_products]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.add_products_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (out : firm.dispute.sums.Sum T)
  (shape : firm.dispute.folds.Shape) (r : program.Ring) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (weights : Std.Usize)
  («at» : Array Std.Usize 2#usize) (near : Slice (alloc.vec.Vec T))
  (w : Slice T) (left : Bool) :
  Result ((firm.dispute.sums.Sum T) × (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1, at1) => firm.dispute.folds.add_products_loop.body
      fieldWholeInst shape r count v weights near w left iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::firm::dispute::folds::add_products]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.add_products
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (out : firm.dispute.sums.Sum T)
  (p : ((Slice (alloc.vec.Vec T)) × firm.dispute.folds.Shape))
  (line : program.Line) (t : ((Slice T) × Std.Usize × Bool))
  («at» : Array Std.Usize 2#usize) :
  Result ((firm.dispute.sums.Sum T) × (Array Std.Usize 2#usize))
  := do
  let (near, shape) := p
  let (w, weights, left) := t
  let i := alloc.vec.Vec.len line.form.products
  firm.dispute.folds.add_products_loop fieldWholeInst
    { start := 0#usize, «end» := i } out shape line.ring line.count
    line.form.products weights «at» near w left

/-- [seed_engine::firm::dispute::folds::through]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.through_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (near : Slice (alloc.vec.Vec T)) (sizes : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (factor : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × T) (T ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (factor, «at»))
  | some l =>
    let v ← Slice.index_usize near l
    let i ← Slice.index_usize sizes l
    let i1 ← «at» / i
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i1
    let factor1 ← fieldWholeInst.checkBigInst.WholeInst.times factor t
    let i2 ← Slice.index_usize sizes l
    let at1 ← «at» % i2
    ok (cont (iter1, at1, factor1))

/-- [seed_engine::firm::dispute::folds::through]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.through_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (near : Slice (alloc.vec.Vec T))
  (sizes : Slice Std.Usize) («at» : Std.Usize) (factor : T) :
  Result (T × Std.Usize)
  := do
  loop
    (fun (iter1, at1, factor1) => firm.dispute.folds.through_loop.body
      fieldWholeInst near sizes iter1 at1 factor1)
    (iter, «at», factor)

/-- [seed_engine::firm::dispute::folds::through]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.through
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (near : Slice (alloc.vec.Vec T)) (sizes : Slice Std.Usize) (i : Std.Usize) :
  Result (T × Std.Usize)
  := do
  let factor ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
  let i1 := Slice.len sizes
  firm.dispute.folds.through_loop fieldWholeInst
    { start := 0#usize, «end» := i1 } near sizes i factor

/-- [seed_engine::firm::dispute::folds::wider]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.wider_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (near : Slice T)
  (after : Slice T) (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / size
    let t ← Slice.index_usize near i1
    let i2 ← i % size
    let t1 ← Slice.index_usize after i2
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t t1
    let out1 ← alloc.vec.Vec.push out t2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::folds::wider]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.wider_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (near : Slice T) (after : Slice T)
  (size : Std.Usize) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.wider_loop.body fieldWholeInst
      near after size iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::wider]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.wider
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (len : Std.Usize)
  (near : Slice T) (after : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len near
  let size ← core.num.Usize.div_ceil len i
  firm.dispute.folds.wider_loop fieldWholeInst
    { start := 0#usize, «end» := len } near after size (alloc.vec.Vec.new T)

/-- [seed_engine::firm::dispute::folds::back]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.back_loop0.body
  {T : Type} (near : Slice (alloc.vec.Vec T))
  (iter : core.ops.range.Range Std.Usize) (sizes : alloc.vec.Vec Std.Usize)
  (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sizes)
  | some l =>
    let sizes1 ← alloc.vec.Vec.push sizes left
    let v ← Slice.index_usize near l
    let i := alloc.vec.Vec.len v
    let left1 ← core.num.Usize.div_ceil left i
    ok (cont (iter1, sizes1, left1))

/-- [seed_engine::firm::dispute::folds::back]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.back_loop0
  {T : Type} (iter : core.ops.range.Range Std.Usize)
  (near : Slice (alloc.vec.Vec T)) (sizes : alloc.vec.Vec Std.Usize)
  (left : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, sizes1, left1) => firm.dispute.folds.back_loop0.body near
      iter1 sizes1 left1)
    (iter, sizes, left)

/-- [seed_engine::firm::dispute::folds::back]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.back_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (near : Slice (alloc.vec.Vec T)) (sizes : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i := Slice.len near
    let i1 ← i - 1#usize
    let l ← i1 - k1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        sizes l
    let v ← Slice.index_usize near l
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref out
    let out1 ← firm.dispute.folds.wider fieldWholeInst i2 s s1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::folds::back]: loop 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.back_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (near : Slice (alloc.vec.Vec T))
  (sizes : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.back_loop1.body fieldWholeInst
      near sizes iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::back]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.back
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (len : Std.Usize)
  (near : Slice (alloc.vec.Vec T)) :
  Result (alloc.vec.Vec T)
  := do
  let t ← fieldWholeInst.checkBigInst.WholeInst.node 1#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ t ] : Array T 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len near
  let sizes ←
    firm.dispute.folds.back_loop0 { start := 0#usize, «end» := i } near
      (alloc.vec.Vec.new Std.Usize) len
  let i1 := Slice.len near
  firm.dispute.folds.back_loop1 fieldWholeInst
    { start := 0#usize, «end» := i1 } near sizes ret

/-- [seed_engine::firm::dispute::folds::table]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.table_loop0.body
  {T : Type} (near : Slice (alloc.vec.Vec T))
  (iter : core.ops.range.Range Std.Usize) (sizes : alloc.vec.Vec Std.Usize)
  (rest : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sizes, rest))
  | some l =>
    let v ← Slice.index_usize near l
    let i := alloc.vec.Vec.len v
    let rest1 ← core.num.Usize.div_ceil rest i
    let sizes1 ← alloc.vec.Vec.push sizes rest1
    ok (cont (iter1, sizes1, rest1))

/-- [seed_engine::firm::dispute::folds::table]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.table_loop0
  {T : Type} (iter : core.ops.range.Range Std.Usize)
  (near : Slice (alloc.vec.Vec T)) (sizes : alloc.vec.Vec Std.Usize)
  (rest : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, sizes1, rest1) => firm.dispute.folds.table_loop0.body near
      iter1 sizes1 rest1)
    (iter, sizes, rest)

/-- [seed_engine::firm::dispute::folds::table]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.table_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (joint : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (left : Bool) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    T)) (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if left
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) joint i
      let i1 ← fieldWholeInst.checkBigInst.PACK
      let i2 ← i % i1
      let t1 ← fieldWholeInst.power i2
      let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t t1
      let out1 ← alloc.vec.Vec.push out t2
      ok (cont (iter1, true, out1))
    else
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) joint i
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, false, out1))

/-- [seed_engine::firm::dispute::folds::table]: loop 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.table_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (left : Bool) (out : alloc.vec.Vec T)
  (joint : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, left1, out1) => firm.dispute.folds.table_loop1.body
      fieldWholeInst joint iter1 left1 out1)
    (iter, left, out)

/-- [seed_engine::firm::dispute::folds::table]: loop body 2:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.table_loop2.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (near : Slice (alloc.vec.Vec T)) (i : Std.Usize)
  (sizes : alloc.vec.Vec Std.Usize) (joint : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let s := alloc.vec.Vec.deref sizes
    let (factor, «at») ← firm.dispute.folds.through fieldWholeInst near s i1
    let i2 ← fieldWholeInst.checkBigInst.PACK
    let i3 ← i2 * i
    let i4 ← i3 + «at»
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) joint i4
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times factor t
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::folds::table]: loop 2:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.table_loop2
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (near : Slice (alloc.vec.Vec T))
  (i : Std.Usize) (sizes : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec T)
  (joint : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.table_loop2.body fieldWholeInst
      near i sizes joint iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::table]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.table
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (near : Slice (alloc.vec.Vec T)) (shape : firm.dispute.folds.Shape)
  (single : Std.Usize) (left : Bool) :
  Result (alloc.vec.Vec T)
  := do
  let (sizes, rest) ←
    firm.dispute.folds.table_loop0 { start := 0#usize, «end» := shape.early }
      near (alloc.vec.Vec.new Std.Usize) single
  let i ← fieldWholeInst.checkBigInst.PACK
  let i1 ← i * shape.kept
  let i2 ← i1 + rest
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (alloc.vec.Vec T)) near
      { start := shape.early }
  let joint ← firm.dispute.folds.back fieldWholeInst i2 s
  let i3 ← fieldWholeInst.checkBigInst.PACK
  let i4 ← i3 * shape.kept
  let out ←
    firm.dispute.folds.table_loop1 fieldWholeInst
      { start := 0#usize, «end» := i4 } left (alloc.vec.Vec.new T) joint
  firm.dispute.folds.table_loop2 fieldWholeInst
    { start := 0#usize, «end» := single } near shape.kept sizes out joint

/-- [seed_engine::firm::dispute::folds::entries]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.entries
  (line : program.Line) (pack : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let b ← program.Ring.whole line.ring
  if b
  then
    let i := alloc.vec.Vec.len line.form.products
    let i1 ← line.count * i
    ok (0#usize, i1)
  else
    let i ← core.num.Usize.div_ceil line.count pack
    let i1 := alloc.vec.Vec.len line.form.products
    let i2 ← i * i1
    let i3 ← program.Line.joined line
    ok (i2, i3)

/-- [seed_engine::firm::dispute::folds::counts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.counts_loop.body
  (plan : program.Plan) (lines : Slice Std.Usize) (slot : Std.Usize)
  (pack : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (groups : Std.Usize) (single : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (groups, single))
  | some i =>
    let i1 ← Slice.index_usize lines i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ← lift (core.option.Option.unwrap_or l.slot 0#usize)
    if i2 = slot
    then
      let i3 ← Slice.index_usize lines i
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Line) plan.lines i3
      let (more, whole) ← firm.dispute.folds.entries l1 pack
      let groups1 ← groups + more
      let single1 ← single + whole
      ok (cont (iter1, groups1, single1))
    else ok (cont (iter1, groups, single))

/-- [seed_engine::firm::dispute::folds::counts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.counts_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (lines : Slice Std.Usize) (slot : Std.Usize) (pack : Std.Usize)
  (groups : Std.Usize) (single : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, groups1, single1) => firm.dispute.folds.counts_loop.body plan
      lines slot pack iter1 groups1 single1)
    (iter, groups, single)

/-- [seed_engine::firm::dispute::folds::counts]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.counts
  (plan : program.Plan) (lines : Slice Std.Usize) (slot : Std.Usize)
  (pack : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i := Slice.len lines
  firm.dispute.folds.counts_loop { start := 0#usize, «end» := i } plan lines
    slot pack 0#usize 1#usize

/-- [seed_engine::firm::dispute::folds::side]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.side_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec T)
  (near : Slice (alloc.vec.Vec T)) (slot : Std.Usize) (left : Bool)
  (early : Std.Usize) (size : Std.Usize) (kept : Std.Usize)
  (weights : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : firm.dispute.sums.Sum T) («at» : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T) × (Array Std.Usize 2#usize)) (program.Plan ×
    (firm.dispute.sums.Sum T) × (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, out, «at»))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let start ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let i2 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    if i2 = slot
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
          v2 { start }
      let i3 ← weights + start
      let (out1, at1) ←
        firm.dispute.folds.add_products fieldWholeInst out (near,
          { early, size, kept }) line (s, i3, left) «at»
      ok (cont (iter1, out1, at1))
    else ok (cont (iter1, out, «at»))

/-- [seed_engine::firm::dispute::folds::side]: loop 0:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.side_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec T) (near : Slice (alloc.vec.Vec T)) (slot : Std.Usize)
  (left : Bool) (out : firm.dispute.sums.Sum T) (early : Std.Usize)
  (size : Std.Usize) (kept : Std.Usize) (weights : Std.Usize)
  («at» : Array Std.Usize 2#usize) :
  Result (program.Plan × (firm.dispute.sums.Sum T) × (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1, at1) => firm.dispute.folds.side_loop0.body
      fieldWholeInst plan v v1 v2 near slot left early size kept weights iter1
      out1 at1)
    (iter, out, «at»)

/-- [seed_engine::firm::dispute::folds::side]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.side_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (slot : Std.Usize) (left : Bool)
  (weights : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : firm.dispute.sums.Sum T) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T) × Std.Usize) ((firm.dispute.sums.Sum T) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, next))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    match line.dot with
    | none => ok (cont (iter1, out, next))
    | some d =>
      if i2 = slot
      then
        let i3 ← fieldWholeInst.checkBigInst.PACK
        let (d1, _) ← program.Dot.checked d i3
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v1 i
        let i5 ← weights + i4
        let out1 ←
          firm.dispute.folds.add_dot fieldWholeInst out plan d1 (i5, left) next
        let i6 ← program.Line.joined line
        let next1 ← next + i6
        ok (cont (iter1, out1, next1))
      else ok (cont (iter1, out, next))

/-- [seed_engine::firm::dispute::folds::side]: loop 1:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.side_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (slot : Std.Usize) (left : Bool) (out : firm.dispute.sums.Sum T)
  (weights : Std.Usize) (next : Std.Usize) :
  Result ((firm.dispute.sums.Sum T) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, next1) => firm.dispute.folds.side_loop1.body
      fieldWholeInst plan v v1 slot left weights iter1 out1 next1)
    (iter, out, next)

/-- [seed_engine::firm::dispute::folds::side]: loop body 2:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.folds.side_loop2.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec program.firm.Last) (slot : Std.Usize) (left : Bool)
  (next : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : firm.dispute.sums.Sum T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (firm.dispute.sums.Sum T)) (firm.dispute.sums.Sum T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    if left && (l.slot = slot)
    then
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.firm.Last) v i
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          out.table next
      let out1 ←
        firm.dispute.sums.Sum.lane fieldWholeInst out l1.mask 0#usize t
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::folds::side]: loop 2:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.folds.side_loop2
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.firm.Last)
  (slot : Std.Usize) (left : Bool) (out : firm.dispute.sums.Sum T)
  (next : Std.Usize) :
  Result (firm.dispute.sums.Sum T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.folds.side_loop2.body fieldWholeInst v
      slot left next iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::folds::side]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.side
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (test : program.firm.Test)
  (rows : firm.dispute.rows.Rows T) (near : Slice (alloc.vec.Vec T))
  (slot : Std.Usize) (left : Bool) :
  Result (firm.dispute.sums.Sum T)
  := do
  let s := alloc.vec.Vec.deref rows.lines
  let i ← fieldWholeInst.checkBigInst.PACK
  let p ← firm.dispute.folds.counts plan s slot i
  let out ← firm.dispute.sums.Sum.new fieldWholeInst
  let (groups, single) := p
  let (test1, early) ←
    if groups = 0#usize
    then ok (test, 0#usize)
    else
      do
      let i1 ← lift (UScalar.cast_fromBool .Usize test.split)
      let i2 ← 1#usize + i1
      ok (test, i2)
  let size ← core.num.Usize.div_ceil groups 8#usize
  let kept ←
    if early = 2#usize
    then
      do
      let v ← Slice.index_usize near 1#usize
      let i1 := alloc.vec.Vec.len v
      core.num.Usize.div_ceil size i1
    else ok size
  let v ←
    firm.dispute.folds.table fieldWholeInst near { early, size, kept } single
      left
  let weights := alloc.vec.Vec.len v
  let i1 ← fieldWholeInst.checkBigInst.PACK
  let i2 ← i1 * kept
  let s1 := alloc.vec.Vec.deref rows.weights
  let v1 ←
    alloc.vec.Vec.extend_from_slice
      fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst v s1
  let i3 := alloc.vec.Vec.len rows.lines
  let (plan1, out1, «at») ←
    firm.dispute.folds.side_loop0 fieldWholeInst
      { start := 0#usize, «end» := i3 } plan rows.lines rows.starts
      rows.weights near slot left { out with table := v1 } early size kept
      weights (Array.make 2#usize [ 0#usize, i2 ])
  let next ← Array.index_usize «at» 1#usize
  let i4 := alloc.vec.Vec.len rows.lines
  let (out2, next1) ←
    firm.dispute.folds.side_loop1 fieldWholeInst
      { start := 0#usize, «end» := i4 } plan1 rows.lines rows.starts slot left
      out1 weights next
  let i5 := alloc.vec.Vec.len test1.lasts
  firm.dispute.folds.side_loop2 fieldWholeInst
    { start := 0#usize, «end» := i5 } test1.lasts slot left out2 next1

/-- [seed_engine::firm::dispute::folds::{impl core::clone::Clone for seed_engine::firm::dispute::folds::Shape}::clone]:
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
def _root_.seed_engine.firm.dispute.folds.Shape.Insts.CoreCloneClone.clone
  (self : firm.dispute.folds.Shape) : Result firm.dispute.folds.Shape := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::folds::{impl core::clone::Clone for seed_engine::firm::dispute::folds::Shape}]
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.folds.Shape.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.folds.Shape := {
  clone := firm.dispute.folds.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::folds::{impl core::marker::Copy for seed_engine::firm::dispute::folds::Shape}]
    Source: 'seed-engine/src/firm/dispute/folds.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.folds.Shape.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.folds.Shape := {
  cloneInst := firm.dispute.folds.Shape.Insts.CoreCloneClone
}

end seed_engine
