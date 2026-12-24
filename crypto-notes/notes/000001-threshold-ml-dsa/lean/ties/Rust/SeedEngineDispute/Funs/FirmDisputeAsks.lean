-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.CheckTrace
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeFolds
import Rust.SeedEngineDispute.Funs.FirmDisputeRows
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::asks::units]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.units (ring : program.Ring) : Result Std.Usize := do
  match ring with
  | program.Ring.Bit => ok 1#usize
  | program.Ring.Residue => ok 1#usize
  | program.Ring.K => ok 256#usize
  | program.Ring.F => ok 11#usize
  | program.Ring.Z _ => ok 1#usize
  | program.Ring.L n => let i ← firm.pads.units n
                        256#usize * i
  | program.Ring.P => ok 1#usize
  | program.Ring.Six => ok 1#usize
  | program.Ring.Short => ok 1#usize
  | program.Ring.P26 => ok 26#usize
  | program.Ring.Large => ok 1#usize
  | program.Ring.Large6 => ok 1#usize

/-- [seed_engine::firm::dispute::asks::packed]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.packed (load : program.firm.Load) : Result Bool := do
  match load.carry with
  | program.firm.Carry.Packed _ => ok true
  | program.firm.Carry.Plain _ => ok false
  | program.firm.Carry.Bare _ => ok false
  | program.firm.Carry.List _ => ok false

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::of]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.of
  (plan : program.Plan)
  (carrier : ((alloc.vec.Vec program.firm.Load) × Std.Usize × Std.Usize))
  (lane : Std.Usize) (set : Std.U32) :
  Result firm.dispute.asks.Spot
  := do
  let (loads, i, first) := carrier
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.firm.Load) loads i
  let l1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.firm.Load) loads i
  let l2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.firm.Load) loads i
  let bundle1 ← firm.dispute.asks.packed l2
  let «class» ← program.firm.class l.ring
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class» firm.pads.Class.Bits
  if bundle1 && b
  then
    let i1 ← first + lane
    let i2 ← i1 % l1.ask.count
    let s ← keys.Terms.small plan.terms
    ok { «class», «at» := i2, count := s.m, step := l1.ask.count }
  else
    let o ← firm.dispute.field.width l.ring
    if bundle1
    then
      match o with
      | none =>
        let o1 ← firm.dispute.field.width l.ring
        match o1 with
        | none =>
          let count ← firm.dispute.asks.units l.ring
          let b1 ←
            firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
              firm.pads.Class.Bits
          let i1 ← if b1
                   then ok 8#usize
                   else ok 1#usize
          let i2 ← first * i1
          let i3 ← lane * count
          let i4 ← i2 + i3
          ok { «class», «at» := i4, count, step := 1#usize }
        | some n =>
          let s := alloc.vec.Vec.deref loads
          let i1 ← program.firm.Plan.pad_at plan s i set
          let «at» ← i1 + lane
          let count ← firm.pads.units n
          let i2 ← l1.ask.count / count
          ok { «class», «at», count, step := i2 }
      | some n =>
        let i1 ← firm.pads.units n
        let s ← keys.Terms.small plan.terms
        let count ← i1 * s.m
        let s1 := alloc.vec.Vec.deref loads
        let i2 ← program.firm.Plan.cover_at plan s1 i
        let i3 ← first + lane
        let i4 ← i3 % l1.ask.count
        let i5 ← i2 + i4
        ok { «class», «at» := i5, count, step := l1.ask.count }
    else
      let o1 ← firm.dispute.field.width l.ring
      match o1 with
      | none =>
        let count ← firm.dispute.asks.units l.ring
        let s := alloc.vec.Vec.deref loads
        let first1 ← program.firm.Plan.pad_at plan s i set
        let b1 ←
          firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
            firm.pads.Class.Bits
        let i1 ← if b1
                 then ok 8#usize
                 else ok 1#usize
        let i2 ← first1 * i1
        let i3 ← lane * count
        let i4 ← i2 + i3
        ok { «class», «at» := i4, count, step := 1#usize }
      | some n =>
        let s := alloc.vec.Vec.deref loads
        let i1 ← program.firm.Plan.pad_at plan s i set
        let «at» ← i1 + lane
        let count ← firm.pads.units n
        let i2 ← l1.ask.count / count
        ok { «class», «at», count, step := i2 }

/-- [seed_engine::firm::dispute::asks::MU]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.MU : Std.Usize := 5#usize

/-- [seed_engine::firm::dispute::asks::GAP]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.GAP : Std.Usize := 4#usize

/-- [seed_engine::firm::dispute::asks::slots_of]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.slots_of_loop.body
  (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (tie : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Wire)) v1 tie
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v2 k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v w
    let i ← 1#u32 <<< n.slot
    let out1 ← lift (out ||| i)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::asks::slots_of]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.slots_of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Wire)) (tie : Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => firm.dispute.asks.slots_of_loop.body v v1 tie iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::asks::slots_of]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.slots_of
  (plan : program.Plan) (tie : Std.Usize) : Result Std.U32 := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      program.Wire)) plan.ties tie
  let i := alloc.vec.Vec.len v
  firm.dispute.asks.slots_of_loop { start := 0#usize, «end» := i } plan.nodes
    plan.ties tie 0#u32

/-- [seed_engine::firm::dispute::asks::mark_ties]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.mark_ties_loop.body
  (plan : program.Plan) (ring : program.Ring)
  (iter : core.ops.range.Range Std.Usize) (slots : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let b ← firm.dispute.folds.direct plan i ring
    if b
    then
      let i1 ← firm.dispute.folds.owners plan i
      let i2 ← core.num.U32.trailing_zeros i1
      let owner ← lift (UScalar.cast .Usize i2)
      let i3 ← firm.dispute.asks.slots_of plan i
      let i4 := Slice.len slots
      let i5 ← owner % i4
      let i6 ← Slice.index_usize slots i5
      let i7 ← lift (i6 ||| i3)
      let s ← Slice.update slots i5 i7
      ok (cont (iter1, s))
    else ok (cont (iter1, slots))

/-- [seed_engine::firm::dispute::asks::mark_ties]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.mark_ties_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (ring : program.Ring) (slots : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, slots1) => firm.dispute.asks.mark_ties_loop.body plan ring
      iter1 slots1)
    (iter, slots)

/-- [seed_engine::firm::dispute::asks::mark_ties]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.mark_ties
  (plan : program.Plan) (ring : program.Ring) (slots : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← firm.dispute.folds.ties plan
  firm.dispute.asks.mark_ties_loop { start := 0#usize, «end» := i } plan ring
    slots

/-- [seed_engine::firm::dispute::asks::gaps]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.gaps_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec program.Numbers) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v i
    let r ← fieldWholeInst.RING
    let m ← Array.index_usize program.MODULI n.modulus
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq m.check r
    let i1 ← lift (UScalar.cast_fromBool .U32 b)
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        slots n1.owner
    let i3 ← lift (i2 ||| i1)
    let slots1 := index_mut_back i3
    ok (cont (iter1, slots1))

/-- [seed_engine::firm::dispute::asks::gaps]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.gaps_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (slots : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, slots1) => firm.dispute.asks.gaps_loop0.body fieldWholeInst v
      iter1 slots1)
    (iter, slots)

/-- [seed_engine::firm::dispute::asks::gaps]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.gaps_loop1.body
  (i : Std.Usize) (slots : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i1 ← k1 / i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) slots
        i1
    let i3 ← k1 % i
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u32)
    if i5 = 1#u32
    then
      let i6 ← k1 / i
      let i7 ← k1 % i
      let out1 ← alloc.vec.Vec.push out (i6, i7)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::asks::gaps]: loop 1:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.gaps_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (slots : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.asks.gaps_loop1.body i slots iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::asks::gaps]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.gaps
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let slots ← alloc.vec.from_elem core.clone.CloneU32 0#u32 plan.terms.n
  let i := alloc.vec.Vec.len plan.numbers
  let slots1 ←
    firm.dispute.asks.gaps_loop0 fieldWholeInst
      { start := 0#usize, «end» := i } plan.numbers slots
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slots1)
  let r ← fieldWholeInst.RING
  let s1 ← firm.dispute.asks.mark_ties plan r s
  let i1 ← plan.terms.n * plan.terms.slots
  let slots2 := deref_mut_back s1
  firm.dispute.asks.gaps_loop1 { start := 0#usize, «end» := i1 }
    plan.terms.slots slots2 (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Public<T>}::holds]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Public.holds
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.asks.Public T) (of : Array Std.Usize 3#usize) :
  Result Bool
  := do
  match self.last with
  | none => ok false
  | some p =>
    let (name1, _) := p
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize name1 of
    if b
    then ok true
    else ok false

/-- [seed_engine::firm::dispute::asks::lies]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.lies
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (w : Std.Usize) (lane : Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len plan.nodes
  if w < i
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    if lane < n.count
    then
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) plan.nodes w
      let c ← program.firm.class n1.ring
      let r ← fieldWholeInst.RING
      let c1 ← program.firm.class r
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq c c1
    else ok false
  else ok false

/-- [seed_engine::firm::dispute::asks::mu]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.mu
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (one : program.firm.Summed) :
  Result ((Option (firm.dispute.sums.Sum T)) × firm.dispute.sums.Cache)
  := do
  let out ← firm.dispute.sums.Sum.new fieldWholeInst
  let (o, cache1) ← firm.dispute.sums.Cache.link cache v
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := one.tie
    let i1 ← program.Plan.count v.plan one.mu
    let v1 ← firm.dispute.folds.tie_weights fieldWholeInst val i 0#usize i1
    let s := alloc.vec.Vec.deref v1
    let out1 ← firm.dispute.sums.Sum.wire fieldWholeInst out one.mu s
    ok (some out1, cache1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (firm.dispute.sums.Sum T) residual
    ok (o1, cache1)

/-- [seed_engine::firm::dispute::asks::opens]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.opens_loop.body
  (v : alloc.vec.Vec program.firm.Last) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    ok (cont (iter1, out || (l.slot = slot)))

/-- [seed_engine::firm::dispute::asks::opens]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.opens_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.firm.Last)
  (slot : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => firm.dispute.asks.opens_loop.body v slot iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::asks::opens]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.opens
  (test : program.firm.Test) (slot : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len test.lasts
  firm.dispute.asks.opens_loop { start := 0#usize, «end» := i } test.lasts slot
    false

/-- [seed_engine::firm::dispute::asks::tests]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.tests
  (plan : program.Plan) : Result (Slice program.firm.Test) := do
  let s ← program.firm.Plan.tallies plan
  let t ← Slice.index_usize s 0#usize
  ok (alloc.vec.Vec.deref t.tests)

/-- [seed_engine::firm::dispute::asks::LEFT]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.LEFT : Std.Usize := 0#usize

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Public<T>}::build]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Public.build
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.asks.Public T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (a : Array Std.Usize 3#usize) :
  Result ((Option (firm.dispute.sums.Sum T)) × firm.dispute.sums.Cache)
  := do
  let kind ← Array.index_usize a 0#usize
  let a1 ← Array.index_usize a 1#usize
  let b ← Array.index_usize a 2#usize
  let s ← firm.dispute.asks.tests v.plan
  let test ← Slice.index_usize s self.test
  match kind.val with
  | 0 =>
    let b1 ← firm.dispute.asks.opens test a1
    if b1
    then
      let s1 := alloc.vec.Vec.deref self.near
      let s2 ←
        firm.dispute.folds.side fieldWholeInst v.plan test self.rows s1 a1
          (0#usize = firm.dispute.asks.LEFT)
      ok (some s2, cache)
    else ok (none, cache)
  | 1 =>
    let b1 ← firm.dispute.asks.opens test a1
    if b1
    then
      let s1 := alloc.vec.Vec.deref self.near
      let s2 ←
        firm.dispute.folds.side fieldWholeInst v.plan test self.rows s1 a1
          (1#usize = firm.dispute.asks.LEFT)
      ok (some s2, cache)
    else ok (none, cache)
  | 2 =>
    if a1 < v.plan.terms.slots
    then
      let s1 ← firm.dispute.folds.claim fieldWholeInst v self.rows a1
      ok (some s1, cache)
    else ok (none, cache)
  | 3 =>
    let b1 ← firm.dispute.asks.lies fieldWholeInst v.plan a1 b
    if b1
    then
      let b2 ← firm.dispute.sums.basic v.plan a1
      if b2
      then ok (none, cache)
      else firm.dispute.sums.expand fieldWholeInst OuterInst v cache outer a1 b
    else ok (none, cache)
  | 4 =>
    if a1 < v.plan.terms.n
    then
      if b < v.plan.terms.slots
      then
        let (o, cache1) ← firm.dispute.sums.Cache.link cache v
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 ← firm.dispute.folds.gap fieldWholeInst v val a1 b
          ok (some s1, cache1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o1 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (firm.dispute.sums.Sum T) residual
          ok (o1, cache1)
      else ok (none, cache)
    else ok (none, cache)
  | 5 =>
    let s1 ← firm.dispute.asks.summed v.plan
    let i := Slice.len s1
    if a1 < i
    then
      let r ← fieldWholeInst.RING
      let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq r program.Ring.F
      if b1
      then
        let s2 ← firm.dispute.asks.summed v.plan
        let s3 ← Slice.index_usize s2 a1
        firm.dispute.asks.mu fieldWholeInst v cache s3
      else ok (none, cache)
    else ok (none, cache)
  | _ => ok (none, cache)

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Public<T>}::sum]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Public.sum
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.asks.Public T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (of : Array Std.Usize 3#usize) :
  Result ((Option (firm.dispute.sums.Sum T)) × (firm.dispute.asks.Public T) ×
    firm.dispute.sums.Cache)
  := do
  let b ← firm.dispute.asks.Public.holds fieldWholeInst self of
  if b
  then
    match self.last with
    | none => ok (none, self, cache)
    | some p => let (_, sum) := p
                ok (some sum, self, cache)
  else
    let (o, cache1) ←
      firm.dispute.asks.Public.build fieldWholeInst OuterInst self v cache
        outer of
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (some val, { self with last := (some (of, val)) }, cache1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o1 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (firm.dispute.sums.Sum T) residual
      ok (o1, self, cache1)

/-- [seed_engine::firm::dispute::asks::PARTS]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.dispute.asks.PARTS : Std.Usize := 81#usize

/-- [seed_engine::firm::dispute::asks::cuts]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.cuts_loop.body
  («from» : Std.Usize) («to» : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← «to» - «from»
    let i1 ← i * k1
    let i2 ← i1 / count
    let i3 ← «from» + i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::asks::cuts]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.cuts_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) (count : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.asks.cuts_loop.body «from» «to» count
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::asks::cuts]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.cuts
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← «to» - «from»
  let count ←
    if i < firm.dispute.asks.PARTS
    then «to» - «from»
    else ok firm.dispute.asks.PARTS
  let i1 ← count + 1#usize
  firm.dispute.asks.cuts_loop { start := 0#usize, «end» := i1 } «from» «to»
    count (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::reach]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.reach
  (self : firm.dispute.asks.Spot) : Result Std.Usize := do
  let i ← self.count - 1#usize
  let i1 ← i * self.step
  let last ← self.at + i1
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Bits
  if b
  then let i2 ← last / 8#usize
       i2 + 1#usize
  else last + 1#usize

/-- [seed_engine::firm::dispute::asks::furthest]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.furthest_loop.body
  (spots : Slice firm.dispute.asks.Spot)
  (iter : core.ops.range.Range Std.Usize) (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done most)
  | some k1 =>
    let s ← Slice.index_usize spots k1
    let reach ← firm.dispute.asks.Spot.reach s
    if reach > most
    then ok (cont (iter1, reach))
    else ok (cont (iter1, most))

/-- [seed_engine::firm::dispute::asks::furthest]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.furthest_loop
  (iter : core.ops.range.Range Std.Usize)
  (spots : Slice firm.dispute.asks.Spot) (most : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, most1) => firm.dispute.asks.furthest_loop.body spots iter1
      most1)
    (iter, most)

/-- [seed_engine::firm::dispute::asks::furthest]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.furthest
  (spots : Slice firm.dispute.asks.Spot) : Result Std.Usize := do
  let i := Slice.len spots
  firm.dispute.asks.furthest_loop { start := 0#usize, «end» := i } spots
    0#usize

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::value]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.value
  (self : firm.dispute.asks.Spot) (bytes : Slice Std.U8)
  (values : Slice Std.U32) (i : Std.Usize) :
  Result Std.U32
  := do
  let i1 ← i * self.step
  let «at» ← self.at + i1
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Bits
  if b
  then
    let i2 ← «at» / 8#usize
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← «at» % 8#usize
    let i6 ← i4 >>> i5
    ok (i6 &&& 1#u32)
  else Slice.index_usize values «at»

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::width]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.width
  (self : firm.dispute.asks.Spot) : Result Std.Usize := do
  let i := read_discriminant self.class
  let i1 ← lift (IScalar.hcast .Usize i)
  Array.index_usize
    (Array.make 4#usize [ 1#usize, 23#usize, 10#usize, 16#usize ]) i1

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::read]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.Spot.read_loop.body
  (c : firm.pads.Class) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (bytes : Slice Std.U8) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (these : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done these)
  | some i3 =>
    let i4 ←
      firm.dispute.asks.Spot.value
        { «class» := c, «at» := i, count := i1, step := i2 } bytes values i3
    let these1 ← alloc.vec.Vec.push these i4
    ok (cont (iter1, these1))

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::read]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.Spot.read_loop
  (iter : core.ops.range.Range Std.Usize) (c : firm.pads.Class) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (bytes : Slice Std.U8)
  (values : Slice Std.U32) (these : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, these1) => firm.dispute.asks.Spot.read_loop.body c i i1 i2
      bytes values iter1 these1)
    (iter, these)

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::read]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.read
  (self : firm.dispute.asks.Spot) (bytes : Slice Std.U8)
  (values : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let these := alloc.vec.Vec.with_capacity Std.U32 self.count
  let these1 ←
    firm.dispute.asks.Spot.read_loop { start := 0#usize, «end» := self.count }
      self.class self.at self.count self.step bytes values these
  let s := alloc.vec.Vec.deref these1
  let i ← firm.dispute.asks.Spot.width self
  let out1 ← wire.put_values out s i
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) these1
  ok out1

/-- [seed_engine::firm::dispute::asks::values]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.values_loop.body
  (label : firm.pads.Label) (spots : Slice firm.dispute.asks.Spot)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (residues : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq label.class
        firm.pads.Class.Bits
    if b
    then
      let s ← Slice.index_usize spots k1
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) bytes k1
      let s1 := alloc.vec.Vec.deref v
      let s2 ← lift (Array.to_slice (Std.Array.empty Std.U32))
      let out1 ← firm.dispute.asks.Spot.read s s1 s2 out
      ok (cont (iter1, out1))
    else
      let s ← Slice.index_usize spots k1
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) residues k1
      let s2 := alloc.vec.Vec.deref v
      let out1 ← firm.dispute.asks.Spot.read s s1 s2 out
      ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::asks::values]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.values_loop
  (iter : core.ops.range.Range Std.Usize) (label : firm.pads.Label)
  (spots : Slice firm.dispute.asks.Spot) (out : alloc.vec.Vec Std.U8)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (residues : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.asks.values_loop.body label spots bytes
      residues iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::asks::values]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.values
  (label : firm.pads.Label) (keys1 : Slice (Array Std.U8 32#usize))
  (sets : Slice Std.U32) (spots : Slice firm.dispute.asks.Spot)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let «from» := alloc.vec.Vec.len out
  let i ← firm.dispute.asks.furthest spots
  let (bytes, residues) ← firm.pads.streams label keys1 sets i
  let i1 := Slice.len spots
  let out1 ←
    firm.dispute.asks.values_loop { start := 0#usize, «end» := i1 } label spots
      out bytes residues
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      out1 { start := «from» }
  ct.open_slice core.marker.CopyU8 s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) residues
  ok out1

/-- [seed_engine::firm::dispute::asks::each]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.each
  (plan : program.Plan) (ring : program.Ring) : Result Std.Usize := do
  let b : Bool ←
    match ring with
    | program.Ring.Bit => ok true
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
  if b
  then let s ← keys.Terms.small plan.terms
       ok s.m
  else ok 1#usize

/-- [seed_engine::firm::dispute::asks::places]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.places
  (load : program.firm.Load) :
  Result (Slice (Std.Usize × Std.Usize × Std.Usize))
  := do
  match load.carry with
  | program.firm.Carry.Packed steps => ok (alloc.vec.Vec.deref steps)
  | program.firm.Carry.Plain _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize ×
      Std.Usize)
  | program.firm.Carry.Bare _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize ×
      Std.Usize)
  | program.firm.Carry.List _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize ×
      Std.Usize)

/-- [seed_engine::firm::dispute::asks::entries]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.entries_loop.body
  (plan : program.Plan) (a : firm.words.Ask) (element : Std.Usize)
  (each : Std.Usize) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 4#usize))) (alloc.vec.Vec (Array Std.Usize 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← k1 / each
    let t ← Slice.index_usize steps i
    let b ← k1 % each
    let (place, slot, first) := t
    let i1 ← b * a.count
    let lane ← i1 + element
    if first <= lane
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps place
      let i2 ← first + s.count
      if lane < i2
      then
        let i3 ← lane - first
        let out1 ←
          alloc.vec.Vec.push out (Array.make 4#usize [ slot, b, place, i3 ] :
            Array Std.Usize 4#usize)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::asks::entries]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.entries_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (a : firm.words.Ask) (element : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 4#usize)) (each : Std.Usize)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.asks.entries_loop.body plan a element
      each steps iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::asks::entries]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.entries
  (plan : program.Plan) (load : program.firm.Load) (element : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  let each ← firm.dispute.asks.each plan load.ring
  let steps ← firm.dispute.asks.places load
  let i := Slice.len steps
  let i1 ← i * each
  firm.dispute.asks.entries_loop { start := 0#usize, «end» := i1 } plan
    load.ask element (alloc.vec.Vec.new (Array Std.Usize 4#usize)) each steps

/-- [seed_engine::firm::dispute::asks::first_in]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.first_in_loop.body
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let (i, _, _) ← Slice.index_usize steps k1
    if i = place
    then let (_, _, i1) ← Slice.index_usize steps k1
         ok (done (some i1))
    else ok (cont iter1)

/-- [seed_engine::firm::dispute::asks::first_in]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.first_in_loop
  (iter : core.ops.range.Range Std.Usize)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (place : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.asks.first_in_loop.body steps place iter1)
    iter

/-- [seed_engine::firm::dispute::asks::first_in]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.first_in
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (place : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len steps
  firm.dispute.asks.first_in_loop { start := 0#usize, «end» := i } steps place

/-- [seed_engine::firm::dispute::asks::first_lane]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.first_lane
  (load : program.firm.Load) (place : Std.Usize) :
  Result (Option Std.Usize)
  := do
  match load.carry with
  | program.firm.Carry.Packed steps =>
    let s := alloc.vec.Vec.deref steps
    firm.dispute.asks.first_in s place
  | program.firm.Carry.Plain «at» =>
    if «at» = place
    then ok (some 0#usize)
    else ok none
  | program.firm.Carry.Bare _ => ok none
  | program.firm.Carry.List _ => ok none

/-- [seed_engine::firm::dispute::asks::carrier]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.carrier_loop.body
  (place : Std.Usize) (loads : alloc.vec.Vec program.firm.Load)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option ((alloc.vec.Vec
    program.firm.Load) × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) loads i
    let o1 ← firm.dispute.asks.first_lane l place
    match o1 with
    | none => ok (cont iter1)
    | some first => ok (done (some (loads, i, first)))

/-- [seed_engine::firm::dispute::asks::carrier]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.carrier_loop
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize)
  (loads : alloc.vec.Vec program.firm.Load) :
  Result (Option ((alloc.vec.Vec program.firm.Load) × Std.Usize × Std.Usize))
  := do
  loop
    (fun iter1 => firm.dispute.asks.carrier_loop.body place loads iter1)
    iter

/-- [seed_engine::firm::dispute::asks::carrier]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.carrier
  (plan : program.Plan) (place : Std.Usize) :
  Result (Option ((alloc.vec.Vec program.firm.Load) × Std.Usize × Std.Usize))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps place
  let loads ← program.firm.Plan.loads plan s.round
  let i := alloc.vec.Vec.len loads
  firm.dispute.asks.carrier_loop { start := 0#usize, «end» := i } place loads

/-- [seed_engine::firm::dispute::asks::shared]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.shared_loop.body
  (plan : program.Plan) (pair : Std.U32) (all : Slice program.firm.Summed)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (before : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, before))
  | some i =>
    let s ← Slice.index_usize all i
    let i1 := s.place
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps i1
    let i2 ← lift (step.senders &&& pair)
    if i2 = pair
    then
      let i3 := alloc.vec.Vec.len out
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          before i3
      let i5 ← i4 + step.count
      let before1 ← alloc.vec.Vec.push before i5
      let out1 ← alloc.vec.Vec.push out i
      ok (cont (iter1, out1, before1))
    else ok (cont (iter1, out, before))

/-- [seed_engine::firm::dispute::asks::shared]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.shared_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (pair : Std.U32) (all : Slice program.firm.Summed)
  (out : alloc.vec.Vec Std.Usize) (before : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1, before1) => firm.dispute.asks.shared_loop.body plan pair
      all iter1 out1 before1)
    (iter, out, before)

/-- [seed_engine::firm::dispute::asks::shared]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.shared
  (plan : program.Plan) (pair : Std.U32) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  let all ← firm.dispute.asks.summed plan
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len all
  firm.dispute.asks.shared_loop { start := 0#usize, «end» := i } plan pair all
    (alloc.vec.Vec.new Std.Usize) ret

/-- [seed_engine::firm::dispute::asks::START]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.START : Std.Usize := 0#usize

/-- [seed_engine::firm::dispute::asks::LEVELS]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.dispute.asks.LEVELS : Std.Usize := 1#usize

/-- [seed_engine::firm::dispute::asks::CUT]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.CUT : Std.Usize := 2#usize

/-- [seed_engine::firm::dispute::asks::ROWS]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.ROWS : Std.Usize := 3#usize

/-- [seed_engine::firm::dispute::asks::ROW]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.ROW : Std.Usize := 4#usize

/-- [seed_engine::firm::dispute::asks::PADS]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.PADS : Std.Usize := 5#usize

/-- [seed_engine::firm::dispute::asks::TIES]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.TIES : Std.Usize := 6#usize

/-- [seed_engine::firm::dispute::asks::PAIR]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.PAIR : Std.Usize := 7#usize

/-- [seed_engine::firm::dispute::asks::CLAIM]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.CLAIM : Std.Usize := 8#usize

/-- [seed_engine::firm::dispute::asks::RIGHT]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.RIGHT : Std.Usize := 1#usize

/-- [seed_engine::firm::dispute::asks::Z]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.Z : Std.Usize := 2#usize

/-- [seed_engine::firm::dispute::asks::LANE]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.dispute.asks.LANE : Std.Usize := 3#usize

/-- [seed_engine::firm::dispute::asks::{impl core::clone::Clone for seed_engine::firm::dispute::asks::Ask}::clone]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Ask.Insts.CoreCloneClone.clone
  (self : firm.dispute.asks.Ask) : Result firm.dispute.asks.Ask := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::clone::Clone for seed_engine::firm::dispute::asks::Ask}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Ask.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.asks.Ask := {
  clone := firm.dispute.asks.Ask.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::marker::Copy for seed_engine::firm::dispute::asks::Ask}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Ask.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.asks.Ask := {
  cloneInst := firm.dispute.asks.Ask.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::marker::StructuralPartialEq for seed_engine::firm::dispute::asks::Ask}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Ask.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.dispute.asks.Ask := {
}

/-- [seed_engine::firm::dispute::asks::{impl core::cmp::PartialEq<seed_engine::firm::dispute::asks::Ask> for seed_engine::firm::dispute::asks::Ask}::eq]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Ask.Insts.CoreCmpPartialEqAsk.eq
  (self : firm.dispute.asks.Ask) (other : firm.dispute.asks.Ask) :
  Result Bool
  := do
  if self.kind = other.kind
  then
    if self.test = other.test
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize self.n
        other.n
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::cmp::PartialEq<seed_engine::firm::dispute::asks::Ask> for seed_engine::firm::dispute::asks::Ask}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
impl_def firm.dispute.asks.Ask.Insts.CoreCmpPartialEqAsk : core.cmp.PartialEq
  firm.dispute.asks.Ask firm.dispute.asks.Ask := {
  eq := firm.dispute.asks.Ask.Insts.CoreCmpPartialEqAsk.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.dispute.asks.Ask.Insts.CoreCmpPartialEqAsk
}

/-- [seed_engine::firm::dispute::asks::{impl core::cmp::Eq for seed_engine::firm::dispute::asks::Ask}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Ask.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.dispute.asks.Ask) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::cmp::Eq for seed_engine::firm::dispute::asks::Ask}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Ask.Insts.CoreCmpEq : core.cmp.Eq firm.dispute.asks.Ask
  := {
  partialEqInst := firm.dispute.asks.Ask.Insts.CoreCmpPartialEqAsk
  assert_fields_are_eq :=
    firm.dispute.asks.Ask.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Ask}::encode]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.Ask.encode_loop.body
  (a : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U32 i1)
    let a1 ← lift (core.num.U32.to_le_bytes i2)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Ask}::encode]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.Ask.encode_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 5#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.asks.Ask.encode_loop.body a iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Ask}::encode]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Ask.encode
  (self : firm.dispute.asks.Ask) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast .U8 self.kind)
  let i1 ← lift (UScalar.cast .U8 self.test)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i, i1 ] : Array Std.U8
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  firm.dispute.asks.Ask.encode_loop { start := 0#usize, «end» := 5#usize }
    self.n ret

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Ask}::decode]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.Ask.decode_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (r : firm.dispute.field.Reader) (n : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.field.Reader × (Array Std.Usize 5#usize))
    (firm.dispute.field.Reader × (Array Std.Usize 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, n))
  | some i =>
    let (i1, r1) ← firm.dispute.field.Reader.number r b
    let a ← Array.update n i i1
    ok (cont (iter1, r1, a))

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Ask}::decode]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.Ask.decode_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (r : firm.dispute.field.Reader) (n : Array Std.Usize 5#usize) :
  Result (firm.dispute.field.Reader × (Array Std.Usize 5#usize))
  := do
  loop
    (fun (iter1, r1, n1) => firm.dispute.asks.Ask.decode_loop.body b iter1 r1
      n1)
    (iter, r, n)

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Ask}::decode]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Ask.decode
  (b : Slice Std.U8) : Result (Option firm.dispute.asks.Ask) := do
  let r ← firm.dispute.field.Reader.new
  let n := Array.repeat 5#usize 0#usize
  let (head, r1) ← firm.dispute.field.Reader.take r b 2#usize
  let (r2, n1) ←
    firm.dispute.asks.Ask.decode_loop { start := 0#usize, «end» := 5#usize } b
      r1 n
  let b1 ← firm.dispute.field.Reader.ends r2 b
  if b1
  then
    let i ← Slice.index_usize head 0#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Slice.index_usize head 1#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    ok (some { kind := i1, test := i3, n := n1 })
  else ok none

/-- [seed_engine::firm::dispute::asks::at_coins]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.at_coins_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (views : Slice (Array Std.U8 64#usize))
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (near : alloc.vec.Vec (alloc.vec.Vec T))
  (far : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec T)) × (alloc.vec.Vec (alloc.vec.Vec T))) ((alloc.vec.Vec
    (alloc.vec.Vec T)) × (alloc.vec.Vec (alloc.vec.Vec T))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (near, far))
  | some l =>
    let i ← l + 1#usize
    let s ← check.trace.stream test i views without
    let (coin, _) ← fieldWholeInst.coin s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        test.blocks l
    let v ← fieldWholeInst.checkBigInst.WholeInst.basis i1 coin
    let near1 ← alloc.vec.Vec.push near v
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        test.blocks l
    let i3 ← 2#usize * i2
    let i4 ← i3 - 1#usize
    let v1 ← fieldWholeInst.checkBigInst.WholeInst.basis i4 coin
    let far1 ← alloc.vec.Vec.push far v1
    ok (cont (iter1, near1, far1))

/-- [seed_engine::firm::dispute::asks::at_coins]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.at_coins_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (test : program.firm.Test)
  (views : Slice (Array Std.U8 64#usize)) (without : Std.U64)
  (near : alloc.vec.Vec (alloc.vec.Vec T))
  (far : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec T)) × (alloc.vec.Vec (alloc.vec.Vec
    T)))
  := do
  loop
    (fun (iter1, near1, far1) => firm.dispute.asks.at_coins_loop.body
      fieldWholeInst test views without iter1 near1 far1)
    (iter, near, far)

/-- [seed_engine::firm::dispute::asks::at_coins]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.at_coins
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (levels : Std.Usize)
  (views : Slice (Array Std.U8 64#usize)) (without : Std.U64) :
  Result ((alloc.vec.Vec (alloc.vec.Vec T)) × (alloc.vec.Vec (alloc.vec.Vec
    T)))
  := do
  firm.dispute.asks.at_coins_loop fieldWholeInst
    { start := 0#usize, «end» := levels } test views without (alloc.vec.Vec.new
    (alloc.vec.Vec T)) (alloc.vec.Vec.new (alloc.vec.Vec T))

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Public<T>}::new]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Public.new
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) («at» : Std.Usize) :
  Result (firm.dispute.asks.Public T)
  := do
  let s ← firm.dispute.asks.tests v.plan
  let test ← Slice.index_usize s «at»
  let p ←
    check.trace.public fieldWholeInst.checkBigInst v.plan test v.views
      v.without
  let lines ← alloc.vec.CloneVec.clone core.clone.CloneUsize test.small
  let (weights, starts) := p
  let s1 := alloc.vec.Vec.deref test.whole
  let lines1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize lines s1
  let i := alloc.vec.Vec.len test.levels
  let (near, far) ←
    firm.dispute.asks.at_coins fieldWholeInst test i v.views v.without
  let r ←
    firm.dispute.rows.Rows.new fieldWholeInst v.plan lines1 starts weights
  ok { test := «at», rows := r, near, far, last := none }

/-- [seed_engine::firm::dispute::asks::{impl core::clone::Clone for seed_engine::firm::dispute::asks::Spot}::clone]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.Insts.CoreCloneClone.clone
  (self : firm.dispute.asks.Spot) : Result firm.dispute.asks.Spot := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::clone::Clone for seed_engine::firm::dispute::asks::Spot}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Spot.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.asks.Spot := {
  clone := firm.dispute.asks.Spot.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::marker::Copy for seed_engine::firm::dispute::asks::Spot}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Spot.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.asks.Spot := {
  cloneInst := firm.dispute.asks.Spot.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::marker::StructuralPartialEq for seed_engine::firm::dispute::asks::Spot}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Spot.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.dispute.asks.Spot := {
}

/-- [seed_engine::firm::dispute::asks::{impl core::cmp::PartialEq<seed_engine::firm::dispute::asks::Spot> for seed_engine::firm::dispute::asks::Spot}::eq]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.Insts.CoreCmpPartialEqSpot.eq
  (self : firm.dispute.asks.Spot) (other : firm.dispute.asks.Spot) :
  Result Bool
  := do
  let b ← firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class other.class
  if b
  then
    if self.at = other.at
    then
      if self.count = other.count
      then ok (self.step = other.step)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::cmp::PartialEq<seed_engine::firm::dispute::asks::Spot> for seed_engine::firm::dispute::asks::Spot}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
impl_def firm.dispute.asks.Spot.Insts.CoreCmpPartialEqSpot : core.cmp.PartialEq
  firm.dispute.asks.Spot firm.dispute.asks.Spot := {
  eq := firm.dispute.asks.Spot.Insts.CoreCmpPartialEqSpot.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.dispute.asks.Spot.Insts.CoreCmpPartialEqSpot
}

/-- [seed_engine::firm::dispute::asks::{impl core::cmp::Eq for seed_engine::firm::dispute::asks::Spot}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.dispute.asks.Spot) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::dispute::asks::{impl core::cmp::Eq for seed_engine::firm::dispute::asks::Spot}]
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.asks.Spot.Insts.CoreCmpEq : core.cmp.Eq firm.dispute.asks.Spot
  := {
  partialEqInst := firm.dispute.asks.Spot.Insts.CoreCmpPartialEqSpot
  assert_fields_are_eq :=
    firm.dispute.asks.Spot.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::dispute::asks::bits_of]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.bits_of
  (ring : program.Ring) : Result (Option Std.Usize) := do
  match ring with
  | program.Ring.Bit => ok none
  | program.Ring.Residue => ok none
  | program.Ring.K => ok none
  | program.Ring.F => ok none
  | program.Ring.Z n => ok (some n)
  | program.Ring.L n => ok (some n)
  | program.Ring.P => ok none
  | program.Ring.Six => ok none
  | program.Ring.Short => ok none
  | program.Ring.P26 => ok none
  | program.Ring.Large => ok none
  | program.Ring.Large6 => ok none

/-- [seed_engine::firm::dispute::asks::wide]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.wide_loop.body
  (units : Slice Std.U32) (n : Std.Usize) (gap : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← firm.pads.value units n i gap
    let i2 ← lift (UScalar.cast .U32 i1)
    let a ← Array.update all i i2
    ok (cont (iter1, a))

/-- [seed_engine::firm::dispute::asks::wide]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.wide_loop
  (iter : core.ops.range.Range Std.Usize) (units : Slice Std.U32)
  (n : Std.Usize) (gap : Std.Usize) (all : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, all1) => firm.dispute.asks.wide_loop.body units n gap iter1
      all1)
    (iter, all)

/-- [seed_engine::firm::dispute::asks::wide]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.wide
  (units : Slice Std.U32) (n : Std.Usize) (count : Std.Usize) (gap : Std.Usize)
  :
  Result (Array Std.U32 256#usize)
  := do
  let all := Array.repeat 256#usize 0#u32
  firm.dispute.asks.wide_loop { start := 0#usize, «end» := count } units n gap
    all

/-- [seed_engine::firm::dispute::asks::first_eight]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.asks.first_eight_loop.body
  (all : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (point : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some c =>
    let i ← Array.index_usize all c
    let i1 ← lift (UScalar.cast .U64 i)
    let a ← Array.update point c i1
    ok (cont (iter1, a))

/-- [seed_engine::firm::dispute::asks::first_eight]: loop 0:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.asks.first_eight_loop
  (iter : core.ops.range.Range Std.Usize) (all : Array Std.U32 256#usize)
  (point : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, point1) => firm.dispute.asks.first_eight_loop.body all iter1
      point1)
    (iter, point)

/-- [seed_engine::firm::dispute::asks::first_eight]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.first_eight
  (all : Array Std.U32 256#usize) : Result (Array Std.U64 8#usize) := do
  let point := Array.repeat 8#usize 0#u64
  firm.dispute.asks.first_eight_loop { start := 0#usize, «end» := 8#usize } all
    point

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::bytes]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.bytes
  (self : firm.dispute.asks.Spot) : Result Std.Usize := do
  let i ← firm.dispute.asks.Spot.width self
  wire.bytes self.count i

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::join]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.join
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.asks.Spot) (base : firm.dispute.field.Base)
  (whole : Bool) (n : Std.Usize) (x : Slice Std.U32) :
  Result (firm.dispute.sums.Value T)
  := do
  let i ← firm.pads.units n
  let count ← self.count / i
  if whole
  then
    let a ← firm.dispute.asks.wide x n count 0#usize
    let s ← lift (Array.to_slice a)
    let t ← fieldWholeInst.along s
    firm.dispute.sums.Value.impl.whole fieldWholeInst t
  else
    let a ← firm.dispute.asks.wide x n count count
    let a1 ← firm.dispute.asks.first_eight a
    firm.dispute.sums.Value.impl.small fieldWholeInst base a1

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::residues]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.residues
  (self : firm.dispute.asks.Spot) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  match self.class with
  | firm.pads.Class.Bits => wire.take_values b 1#usize self.count
  | firm.pads.Class.Long => wire.take_residues b self.count
  | firm.pads.Class.Short => fp.take b self.count
  | firm.pads.Class.Wide => fp.take b self.count
  | firm.pads.Class.Large => fp.take b self.count

/-- [seed_engine::firm::dispute::asks::{seed_engine::firm::dispute::asks::Spot}::take]:
    Source: 'seed-engine/src/firm/dispute/asks.rs' -/
def _root_.seed_engine.firm.dispute.asks.Spot.take
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.asks.Spot) (base : firm.dispute.field.Base)
  (ring : program.Ring) (r : firm.dispute.field.Reader)
  (message : Slice Std.U8) :
  Result ((firm.dispute.sums.Value T) × firm.dispute.field.Reader)
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Bits
  if b && (self.count = 256#usize)
  then
    let (t, r1) ← firm.dispute.field.Reader.whole fieldWholeInst r message
    let v ← firm.dispute.sums.Value.impl.whole fieldWholeInst t
    ok (v, r1)
  else
    let i ← firm.dispute.asks.Spot.bytes self
    let (b1, r1) ← firm.dispute.field.Reader.take r message i
    let o ← firm.dispute.asks.bits_of ring
    let r2 ← wire.take_values b1 self.count 16#usize
    match o with
    | none =>
      let r3 ← firm.dispute.asks.Spot.residues self b1
      match r3 with
      | core.result.Result.Ok x =>
        let i1 := alloc.vec.Vec.len x
        if i1 > 1#usize
        then
          let s := alloc.vec.Vec.deref x
          let t ← fieldWholeInst.along s
          let v ← firm.dispute.sums.Value.impl.whole fieldWholeInst t
          ok (v, r1)
        else
          let i2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
              x 0#usize
          let a ← firm.dispute.field.pt i2
          let v ← firm.dispute.sums.Value.impl.small fieldWholeInst base a
          ok (v, r1)
      | core.result.Result.Err _ =>
        let v ←
          firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
            fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
        ok (v, { r1 with good := false })
    | some n =>
      match r2 with
      | core.result.Result.Ok x =>
        let b2 ← program.Ring.whole ring
        let s := alloc.vec.Vec.deref x
        let v ← firm.dispute.asks.Spot.join fieldWholeInst self base b2 n s
        ok (v, r1)
      | core.result.Result.Err _ =>
        let r3 ← firm.dispute.asks.Spot.residues self b1
        match r3 with
        | core.result.Result.Ok x =>
          let i1 := alloc.vec.Vec.len x
          if i1 > 1#usize
          then
            let s := alloc.vec.Vec.deref x
            let t ← fieldWholeInst.along s
            let v ← firm.dispute.sums.Value.impl.whole fieldWholeInst t
            ok (v, r1)
          else
            let i2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) x 0#usize
            let a ← firm.dispute.field.pt i2
            let v ← firm.dispute.sums.Value.impl.small fieldWholeInst base a
            ok (v, r1)
        | core.result.Result.Err _ =>
          let v ←
            firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
              fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
          ok (v, { r1 with good := false })

end seed_engine
