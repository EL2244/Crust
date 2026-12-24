-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeWalk
import Rust.SeedEngineDispute.Funs.FirmDisputeWalkLevels
import Rust.SeedEngineDispute.Funs.FirmDisputeWalkPads
import Rust.SeedEngineDispute.Funs.FirmDisputeWalkParts
import Rust.SeedEngineDispute.Funs.FirmDisputeWalkRow
import Rust.SeedEngineDispute.Funs.FirmDisputeWalkStart
import Rust.SeedEngineDispute.Funs.FirmDisputeWalkTies
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::walk::take::missing]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.take.missing_loop.body
  (all : Slice (Option (alloc.vec.Vec Std.U8)))
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (late : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done late)
  | some j =>
    let o1 ← Slice.index_usize all j
    let b := core.option.Option.is_none o1
    let i ← lift (UScalar.cast_fromBool .U32 b)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list j
    let i2 ← i <<< i1
    let late1 ← lift (late ||| i2)
    ok (cont (iter1, late1))

/-- [seed_engine::firm::dispute::walk::take::missing]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.take.missing_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (Option (alloc.vec.Vec Std.U8)))
  (list : alloc.vec.Vec Std.Usize) (late : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, late1) => firm.dispute.walk.take.missing_loop.body all list
      iter1 late1)
    (iter, late)

/-- [seed_engine::firm::dispute::walk::take::missing]:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
def _root_.seed_engine.firm.dispute.walk.take.missing
  («from» : Std.U32) (all : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result Std.U32
  := do
  let list ← program.members «from»
  let i := Slice.len all
  firm.dispute.walk.take.missing_loop { start := 0#usize, «end» := i } all list
    0#u32

/-- [seed_engine::firm::dispute::walk::take::sworn]:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
def _root_.seed_engine.firm.dispute.walk.take.sworn
  (p : (firm.claims.Roster × (Array Std.U8 64#usize))) (q : firm.spot.Spot)
  (p1 : (Std.Usize × (alloc.vec.Vec Std.U8))) (answer : Slice Std.U8) :
  Result (firm.spot.Signed × Bool)
  := do
  let (roster, setup1) := p
  let («by», values) := p1
  let len ← firm.spot.Spot.bytes q
  let i := Slice.len answer
  if i > len
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) answer
        { «end» := len }
    let b ←
      Slice.Insts.CoreCmpPartialEqVec.eq Global core.cmp.PartialEqU8 s values
    if b
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) answer
          { start := len }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let good ←
        firm.spot.Spot.holds q roster setup1 { «by», values, signature := v }
      ok ({ «by», values, signature := v }, good)
    else ok ({ «by», values, signature := (alloc.vec.Vec.new Std.U8) }, false)
  else ok ({ «by», values, signature := (alloc.vec.Vec.new Std.U8) }, false)

/-- [seed_engine::firm::dispute::walk::take::keyed]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.take.keyed_loop.body
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (held : Std.U32)
  (bad : Std.U32) (late : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.U32 × Std.U32 × Std.U32) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.U32 × Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, held, bad, late))
  | some j =>
    let o1 ← Slice.index_usize answers j
    match o1 with
    | none =>
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          list j
      let i1 ← 1#u32 <<< i
      let late1 ← lift (late ||| i1)
      ok (cont (iter1, points, held, bad, late1))
    | some x =>
      let i := alloc.vec.Vec.len x
      if i = 32#usize
      then
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            list j
        let i2 ← 1#u32 <<< i1
        let held1 ← lift (held ||| i2)
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 x
        let points1 ← alloc.vec.Vec.push points v
        ok (cont (iter1, points1, held1, bad, late))
      else
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            list j
        let i2 ← 1#u32 <<< i1
        let bad1 ← lift (bad ||| i2)
        ok (cont (iter1, points, held, bad1, late))

/-- [seed_engine::firm::dispute::walk::take::keyed]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.take.keyed_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (list : alloc.vec.Vec Std.Usize)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (held : Std.U32)
  (bad : Std.U32) (late : Std.U32) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.U32 × Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, points1, held1, bad1, late1) =>
      firm.dispute.walk.take.keyed_loop.body answers list iter1 points1 held1
      bad1 late1)
    (iter, points, held, bad, late)

/-- [seed_engine::firm::dispute::walk::take::keyed]:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
def _root_.seed_engine.firm.dispute.walk.take.keyed
  (on : (keys.Terms × (Array Std.U8 64#usize))) (q : firm.spot.Spot)
  (claims : Slice firm.spot.Signed) («from» : Std.U32)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result firm.dispute.Next
  := do
  let list ← program.members «from»
  let i := alloc.vec.Vec.len list
  let (points, held, bad, late) ←
    firm.dispute.walk.take.keyed_loop { start := 0#usize, «end» := i } answers
      list (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) 0#u32 0#u32 0#u32
  let s := alloc.vec.Vec.deref points
  let o ← firm.spot.Spot.named q on claims held s
  match o with
  | none =>
    if bad != 0#u32
    then ok (firm.dispute.Next.End (firm.Fault.Named bad))
    else
      if late != 0#u32
      then ok (firm.dispute.Next.End (firm.Fault.Late late))
      else ok firm.dispute.walk.STUCK
  | some set =>
    let i1 ← lift (set ||| bad)
    ok (firm.dispute.Next.End (firm.Fault.Named i1))

/-- [seed_engine::firm::dispute::walk::take::{seed_engine::firm::dispute::walk::Walk<T>}::signed]:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
def _root_.seed_engine.firm.dispute.walk.take.Walk.signed
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
  (p : (firm.claims.Roster × (Array Std.U8 64#usize)))
  (p1 : (firm.spot.Spot × ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T))
  := do
  let (q, (a, b)) := p1
  let two ← program.members self.asked
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) two
      0#usize
  let o ← Slice.index_usize answers 0#usize
  let s ← firm.dispute.walk.bytes o
  let (a1, first) ← firm.dispute.walk.take.sworn p q (i, a) s
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) two
      1#usize
  let o1 ← Slice.index_usize answers 1#usize
  let s1 ← firm.dispute.walk.bytes o1
  let (b1, second) ← firm.dispute.walk.take.sworn p q (i1, b) s1
  let i2 ← lift (UScalar.cast_fromBool .U32 (¬ first))
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) two
      0#usize
  let i4 ← i2 <<< i3
  let i5 ← lift (UScalar.cast_fromBool .U32 (¬ second))
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) two
      1#usize
  let i7 ← i5 <<< i6
  let i8 ← lift (i4 ||| i7)
  let r ← firm.dispute.walk.named i8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let out ← firm.spot.Spot.request q (Array.make 2#usize [ a1, b1 ])
    ok (core.result.Result.Ok (firm.dispute.Next.Key out),
      {
        self
          with
          wait :=
            (firm.dispute.walk.Wait.Key q (Array.make 2#usize [ a1, b1 ]))
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
    ok (r1, self)

/-- [seed_engine::firm::dispute::walk::take::{seed_engine::firm::dispute::walk::Walk<T>}::step]:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
def _root_.seed_engine.firm.dispute.walk.take.Walk.step
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (p : (firm.dispute.walk.Desk × firm.claims.Roster))
  (cache : firm.dispute.sums.Cache) (outer : O)
  (wait : firm.dispute.walk.Wait T)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache)
  := do
  let (d, roster) := p
  let s ← firm.dispute.asks.tests d.v.plan
  let test ← Slice.index_usize s self.ask.test
  match wait with
  | firm.dispute.walk.Wait.Start =>
    firm.dispute.walk.start.Walk.start fieldWholeInst OuterInst self d cache
      outer test answers
  | firm.dispute.walk.Wait.Levels left parts =>
    let s1 := alloc.vec.Vec.deref left
    let s2 := alloc.vec.Vec.deref parts
    firm.dispute.walk.levels.Walk.levels fieldWholeInst OuterInst self 
      d.v cache outer (test, s1, s2) answers
  | firm.dispute.walk.Wait.Sum before =>
    let s1 := alloc.vec.Vec.deref before
    firm.dispute.walk.parts.Walk.parts fieldWholeInst OuterInst self 
      d.v cache outer s1 answers
  | firm.dispute.walk.Wait.Term before =>
    let s1 := alloc.vec.Vec.deref before
    let s2 ← lift (Array.to_slice (Std.Array.empty (Array Std.U64 8#usize)))
    firm.dispute.walk.row.Walk.row fieldWholeInst OuterInst self d.v cache
      outer (s1, s2, true) answers
  | firm.dispute.walk.Wait.Part parts =>
    let s1 ← lift (Array.to_slice (Std.Array.empty T))
    let s2 := alloc.vec.Vec.deref parts
    firm.dispute.walk.row.Walk.row fieldWholeInst OuterInst self d.v cache
      outer (s1, s2, false) answers
  | firm.dispute.walk.Wait.Pads terms1 =>
    let s1 := alloc.vec.Vec.deref terms1
    let (r, self1) ←
      firm.dispute.walk.pads.Walk.padded fieldWholeInst self d cache s1 answers
    ok (r, self1, cache)
  | firm.dispute.walk.Wait.Ties gap =>
    let s1 := alloc.vec.Vec.deref gap
    firm.dispute.walk.ties.Walk.ties fieldWholeInst OuterInst self d cache
      outer s1 answers
  | firm.dispute.walk.Wait.Claim q values =>
    let (r, self1) ←
      firm.dispute.walk.take.Walk.signed fieldWholeInst self (roster, 
        d.setup) (q, values) answers
    ok (r, self1, cache)
  | firm.dispute.walk.Wait.Key _ _ =>
    ok (core.result.Result.Err firm.dispute.walk.STUCK, self, cache)
  | firm.dispute.walk.Wait.Over =>
    ok (core.result.Result.Err firm.dispute.walk.STUCK, self, cache)

/-- [seed_engine::firm::dispute::walk::take::{seed_engine::firm::dispute::walk::Walk<T>}::answered]:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
def _root_.seed_engine.firm.dispute.walk.take.Walk.answered
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (on : (firm.dispute.walk.Desk × firm.claims.Roster))
  (cache : firm.dispute.sums.Cache) (outer : O)
  (p : ((firm.dispute.walk.Wait T) × Std.U32))
  (all : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  let (wait, «from») := p
  let late ← firm.dispute.walk.take.missing «from» all
  if «from» != self.asked
  then ok (firm.dispute.walk.STUCK, self, cache)
  else
    if late != 0#u32
    then ok (firm.dispute.Next.End (firm.Fault.Late late), self, cache)
    else
      let (r, self1, cache1) ←
        firm.dispute.walk.take.Walk.step fieldWholeInst OuterInst self on cache
          outer wait all
      match r with
      | core.result.Result.Ok next => ok (next, self1, cache1)
      | core.result.Result.Err next => ok (next, self1, cache1)

/-- [seed_engine::firm::dispute::walk::take::{seed_engine::firm::dispute::walk::Walk<T>}::take]:
    Source: 'seed-engine/src/firm/dispute/walk/take.rs' -/
def _root_.seed_engine.firm.dispute.walk.take.Walk.take
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (p : (firm.dispute.walk.Desk × firm.claims.Roster))
  (cache : firm.dispute.sums.Cache) (outer : O) («from» : Std.U32)
  (all : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  let (d, _) := p
  let (wait, w) := core.mem.replace self.wait firm.dispute.walk.Wait.Over
  let i := Slice.len all
  let i1 ← core.num.U32.count_ones «from»
  let i2 ← lift (UScalar.cast .Usize i1)
  if i != i2
  then ok (firm.dispute.walk.STUCK, { self with wait := w }, cache)
  else
    let i3 ← «from» >>> d.v.plan.terms.n
    if i3 != 0#u32
    then ok (firm.dispute.walk.STUCK, { self with wait := w }, cache)
    else
      match wait with
      | firm.dispute.walk.Wait.Start =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (firm.dispute.walk.Wait.Start,
          «from») all
      | firm.dispute.walk.Wait.Levels _ _ =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (wait, «from») all
      | firm.dispute.walk.Wait.Sum _ =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (wait, «from») all
      | firm.dispute.walk.Wait.Term _ =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (wait, «from») all
      | firm.dispute.walk.Wait.Part _ =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (wait, «from») all
      | firm.dispute.walk.Wait.Pads _ =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (wait, «from») all
      | firm.dispute.walk.Wait.Ties _ =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (wait, «from») all
      | firm.dispute.walk.Wait.Claim _ _ =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (wait, «from») all
      | firm.dispute.walk.Wait.Key q claims =>
        let s ← lift (Array.to_slice claims)
        let n ←
          firm.dispute.walk.take.keyed (d.v.plan.terms, d.setup) q s «from» all
        ok (n, { self with wait := w }, cache)
      | firm.dispute.walk.Wait.Over =>
        firm.dispute.walk.take.Walk.answered fieldWholeInst OuterInst
          { self with wait := w } p cache outer (firm.dispute.walk.Wait.Over,
          «from») all

end seed_engine
