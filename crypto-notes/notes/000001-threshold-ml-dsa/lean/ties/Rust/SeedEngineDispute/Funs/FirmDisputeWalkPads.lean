-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.SeedEngineDispute.Funs.FirmDisputeWalk
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SortUnstable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::walk::pads::indicator]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.indicator
  (terms1 : keys.Terms) (base : firm.dispute.field.Base) (j : Std.Usize)
  (slots : (Std.Usize × Std.Usize)) (s : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq base.class
      firm.pads.Class.Wide
  if b
  then bundle.firm.wide_indicator terms1 j slots s
  else
    let i ← bundle.firm.indicator terms1 base.class j slots s
    firm.dispute.field.pt i

/-- [seed_engine::firm::dispute::walk::pads::zeros]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.zeros
  (terms1 : keys.Terms) (base : firm.dispute.field.Base) (j : Std.Usize)
  (slots : (Std.Usize × Std.Usize)) (outside : Std.U32) :
  Result (Array Std.U64 8#usize)
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq base.class
      firm.pads.Class.Wide
  if b
  then
    let i ← lift (UScalar.cast .U8 j)
    let i1 ← i + 1#u8
    bundle.firm.wide_zeros terms1 i1 slots core.num.Usize.MAX outside
  else
    let i ←
      bundle.firm.zeros terms1 base.class j slots core.num.Usize.MAX outside
    firm.dispute.field.pt i

/-- [seed_engine::firm::dispute::walk::pads::pairs]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.pairs_loop.body
  (asked : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i := Slice.len asked
    let i1 ← k1 / i
    let i2 := Slice.len asked
    let i3 ← k1 % i2
    if i1 < i3
    then
      let i4 := Slice.len asked
      let i5 ← k1 / i4
      let i6 ← Slice.index_usize asked i5
      let i7 ← 1#u32 <<< i6
      let i8 := Slice.len asked
      let i9 ← k1 % i8
      let i10 ← Slice.index_usize asked i9
      let i11 ← 1#u32 <<< i10
      let i12 ← lift (i7 ||| i11)
      let out1 ← alloc.vec.Vec.push out i12
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::walk::pads::pairs]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (asked : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.pads.pairs_loop.body asked iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::pads::pairs]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.pairs
  (asked : Slice Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len asked
  let i1 := Slice.len asked
  let i2 ← i * i1
  firm.dispute.walk.pads.pairs_loop { start := 0#usize, «end» := i2 } asked
    (alloc.vec.Vec.new Std.U32)

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Under}::new]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Under.new
  (plan : program.Plan) (place : Std.Usize) (lane : Std.Usize)
  (asked : Slice Std.Usize) :
  Result (Option firm.dispute.walk.pads.Under)
  := do
  let o ← firm.dispute.asks.carrier plan place
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v, i, i1) := val
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) v i
    let bundle1 ← firm.dispute.asks.packed l
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) v i
    let element ←
      if bundle1
      then do
           let i2 ← i1 + lane
           i2 % l1.ask.count
      else ok lane
    let l2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) v i
    let all ← firm.dispute.asks.entries plan l2 element
    let sets ←
      if bundle1
      then firm.crew.covers plan.terms plan.parties.preparers
      else firm.dispute.walk.pads.pairs asked
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sets)
    let s1 ← core.slice.Slice.sort_unstable core.cmp.OrdU32 s
    let sets1 := deref_mut_back s1
    ok (some { place, lane, carrier := val, element, all, sets := sets1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      firm.dispute.walk.pads.Under residual

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Under}::load]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Under.load
  (self : firm.dispute.walk.pads.Under) : Result program.firm.Load := do
  let (v, i, _) := self.carrier
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.firm.Load)
    v i

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Under}::count]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Under.count
  (self : firm.dispute.walk.pads.Under) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.all)

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Under}::keys]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Under.keys
  (self : firm.dispute.walk.pads.Under) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.sets)

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Under}::mine]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.Under.mine_loop.body
  (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) v k1
    let i2 ← Array.index_usize a 2#usize
    if i2 = i
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.Usize 4#usize)) v k1
      let i3 ← Array.index_usize a1 3#usize
      if i3 = i1
      then
        let out1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.Usize 4#usize)) v k1
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Under}::mine]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.Under.mine_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 4#usize)) (out : Array Std.Usize 4#usize)
  :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.pads.Under.mine_loop.body i i1 v
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Under}::mine]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Under.mine
  (self : firm.dispute.walk.pads.Under) :
  Result (Array Std.Usize 4#usize)
  := do
  let out := Array.repeat 4#usize 0#usize
  let i := alloc.vec.Vec.len self.all
  firm.dispute.walk.pads.Under.mine_loop { start := 0#usize, «end» := i }
    self.place self.lane self.all out

/-- [seed_engine::firm::dispute::walk::pads::{impl core::clone::Clone for seed_engine::firm::dispute::walk::pads::Said}::clone]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Said.Insts.CoreCloneClone.clone
  (self : firm.dispute.walk.pads.Said) :
  Result firm.dispute.walk.pads.Said
  := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::walk::pads::{impl core::clone::Clone for seed_engine::firm::dispute::walk::pads::Said}]
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.pads.Said.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.walk.pads.Said := {
  clone := firm.dispute.walk.pads.Said.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::walk::pads::{impl core::marker::Copy for seed_engine::firm::dispute::walk::pads::Said}]
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.pads.Said.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.walk.pads.Said := {
  cloneInst := firm.dispute.walk.pads.Said.Insts.CoreCloneClone
}

/-- [seed_engine::firm::dispute::walk::pads::said]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.said
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (x : firm.dispute.walk.pads.Said) :
  Result (Slice Std.U8)
  := do
  let o ← Slice.index_usize answers x.rank
  let s ← firm.dispute.walk.bytes o
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) s { start := x.from, «end» := x.to }

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::pads::Heard}::note]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Heard.note
  (self : firm.dispute.walk.pads.Heard)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) (k1 : Std.Usize)
  (x : firm.dispute.walk.pads.Said) :
  Result firm.dispute.walk.pads.Heard
  := do
  let first ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      firm.dispute.walk.pads.Said)) self.first k1
  match first with
  | none =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        firm.dispute.walk.pads.Said)) self.first k1
    let v := index_mut_back (some x)
    ok { self with first := v }
  | some one =>
    let s ← firm.dispute.walk.pads.said answers one
    let s1 ← firm.dispute.walk.pads.said answers x
    let b ←
      core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then ok { self with other := (some (k1, one, x)) }
    else ok self

/-- [seed_engine::firm::dispute::walk::pads::key_weight]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.key_weight
  (plan : program.Plan) (base : firm.dispute.field.Base)
  (load : program.firm.Load) (me : Std.Usize) (set : Std.U32) :
  Result (Array Std.U64 8#usize)
  := do
  let b ← firm.dispute.asks.packed load
  if b
  then
    let i ← lift (~~~ set)
    let i1 ← lift (plan.parties.preparers &&& i)
    firm.dispute.walk.pads.zeros plan.terms base me load.ask.slots i1
  else
    let i ← 1#u32 <<< me
    let i1 ← i - 1#u32
    let i2 ← lift (set &&& i1)
    if i2 != 0#u32
    then
      let a := Array.repeat 8#usize 0#u64
      let a1 ← firm.dispute.field.pt 1#u32
      firm.dispute.field.Base.sub base a a1
    else firm.dispute.field.pt 1#u32

/-- [seed_engine::firm::dispute::walk::pads::place_of]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.place_of
  (good : Bool) (p : (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (len : Std.Usize) :
  Result firm.dispute.walk.pads.Said
  := do
  let («by», rank) := p
  if good
  then let i ← «at» + len
       ok { «by», rank, «from» := «at», «to» := i }
  else ok { «by», rank, «from» := 0#usize, «to» := 0#usize }

/-- [seed_engine::firm::dispute::walk::pads::add_key]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.add_key
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (t : (program.Plan × firm.dispute.walk.pads.Under × firm.dispute.field.Base))
  (p : (Std.Usize × Std.Usize))
  (t1 : ((Slice (Option (alloc.vec.Vec Std.U8))) × Std.Usize × Std.Usize))
  (r : firm.dispute.field.Reader) (sum : firm.dispute.sums.Value T)
  (heard : firm.dispute.walk.pads.Heard) :
  Result (Std.Usize × firm.dispute.field.Reader × (firm.dispute.sums.Value T) ×
    firm.dispute.walk.pads.Heard)
  := do
  let (plan, under, base) := t
  let (answers, k1, «at») := t1
  let (me, rank) := p
  let set ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      under.sets k1
  let load ← firm.dispute.walk.pads.Under.load under
  let i ← set >>> me
  let i1 ← lift (i &&& 1#u32)
  if i1 = 0#u32
  then ok («at», r, sum, heard)
  else
    let spot ← firm.dispute.asks.Spot.of plan under.carrier under.lane set
    let o ← Slice.index_usize answers rank
    let s ← firm.dispute.walk.bytes o
    let (value, r1) ←
      firm.dispute.asks.Spot.take fieldWholeInst spot base load.ring r s
    let weight ← firm.dispute.walk.pads.key_weight plan base load me set
    let a ← firm.dispute.field.Base.mul base weight value.small
    let a1 ← firm.dispute.field.Base.add base sum.small a
    let t2 ← fieldWholeInst.small base weight
    let t3 ← fieldWholeInst.checkBigInst.WholeInst.times t2 value.whole
    let t4 ← fieldWholeInst.checkBigInst.WholeInst.plus sum.whole t3
    let i2 ← firm.dispute.asks.Spot.bytes spot
    let s1 ← firm.dispute.walk.pads.place_of r1.good p «at» i2
    let heard1 ← firm.dispute.walk.pads.Heard.note heard answers k1 s1
    let i3 ← firm.dispute.asks.Spot.bytes spot
    let at1 ← «at» + i3
    ok (at1, r1, { small := a1, whole := t4 }, heard1)

/-- [seed_engine::firm::dispute::walk::pads::add_keys]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.add_keys_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) («by» : (Std.Usize × Std.Usize))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) (plan : program.Plan)
  (under : firm.dispute.walk.pads.Under)
  (iter : core.ops.range.Range Std.Usize) (r : firm.dispute.field.Reader)
  (sum : firm.dispute.sums.Value T) (heard : firm.dispute.walk.pads.Heard)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.field.Reader × (firm.dispute.sums.Value T) ×
    firm.dispute.walk.pads.Heard × Std.Usize) (firm.dispute.field.Reader ×
    (firm.dispute.sums.Value T) × firm.dispute.walk.pads.Heard))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, sum, heard))
  | some k1 =>
    let (at1, r1, sum1, heard1) ←
      firm.dispute.walk.pads.add_key fieldWholeInst (plan, under, base) «by»
        (answers, k1, «at») r sum heard
    ok (cont (iter1, r1, sum1, heard1, at1))

/-- [seed_engine::firm::dispute::walk::pads::add_keys]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.add_keys_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  («by» : (Std.Usize × Std.Usize))
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (r : firm.dispute.field.Reader) (sum : firm.dispute.sums.Value T)
  (heard : firm.dispute.walk.pads.Heard) (plan : program.Plan)
  (under : firm.dispute.walk.pads.Under) («at» : Std.Usize) :
  Result (firm.dispute.field.Reader × (firm.dispute.sums.Value T) ×
    firm.dispute.walk.pads.Heard)
  := do
  loop
    (fun (iter1, r1, sum1, heard1, at1) =>
      firm.dispute.walk.pads.add_keys_loop.body fieldWholeInst base «by»
      answers plan under iter1 r1 sum1 heard1 at1)
    (iter, r, sum, heard, «at»)

/-- [seed_engine::firm::dispute::walk::pads::add_keys]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.add_keys
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (t : (program.Plan × firm.dispute.walk.pads.Under × firm.dispute.field.Base))
  («by» : (Std.Usize × Std.Usize))
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (r : firm.dispute.field.Reader) (sum : firm.dispute.sums.Value T)
  (heard : firm.dispute.walk.pads.Heard) :
  Result (firm.dispute.field.Reader × (firm.dispute.sums.Value T) ×
    firm.dispute.walk.pads.Heard)
  := do
  let (plan, under, base) := t
  let i ← firm.dispute.walk.pads.Under.count under
  let i1 ← firm.dispute.field.Base.bytes base
  let «at» ← i * i1
  let i2 ← firm.dispute.walk.pads.Under.keys under
  firm.dispute.walk.pads.add_keys_loop fieldWholeInst
    { start := 0#usize, «end» := i2 } base «by» answers r sum heard plan under
    «at»

/-- [seed_engine::firm::dispute::walk::pads::smalls]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.smalls_loop.body
  (base : firm.dispute.field.Base) (answer : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (r : firm.dispute.field.Reader)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.field.Reader × (alloc.vec.Vec (Array Std.U64 8#usize)))
    ((alloc.vec.Vec (Array Std.U64 8#usize)) × firm.dispute.field.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, r))
  | some _ =>
    let (a, r1) ← firm.dispute.field.Reader.small r answer base
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, r1, out1))

/-- [seed_engine::firm::dispute::walk::pads::smalls]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.smalls_loop
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (r : firm.dispute.field.Reader) (answer : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result ((alloc.vec.Vec (Array Std.U64 8#usize)) × firm.dispute.field.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => firm.dispute.walk.pads.smalls_loop.body base
      answer iter1 r1 out1)
    (iter, r, out)

/-- [seed_engine::firm::dispute::walk::pads::smalls]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.pads.smalls
  (base : firm.dispute.field.Base) (count : Std.Usize)
  (r : firm.dispute.field.Reader) (answer : Slice Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U64 8#usize)) × firm.dispute.field.Reader)
  := do
  firm.dispute.walk.pads.smalls_loop { start := 0#usize, «end» := count } base
    r answer (alloc.vec.Vec.new (Array Std.U64 8#usize))

/-- [seed_engine::firm::dispute::walk::pads::bundle]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.bundle_loop.body
  (terms1 : keys.Terms) (base : firm.dispute.field.Base)
  (under : firm.dispute.walk.pads.Under) (me : Std.Usize)
  (own : Slice (Array Std.U64 8#usize)) (slots : (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) under.all k1
    let i ← Array.index_usize a 0#usize
    let factor ← firm.dispute.walk.pads.indicator terms1 base me slots i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) under.all k1
    let i1 ← Array.index_usize a1 1#usize
    let a2 ← firm.dispute.field.Base.power base i1
    let a3 ← firm.dispute.field.Base.mul base factor a2
    let a4 ← Slice.index_usize own k1
    let a5 ← firm.dispute.field.Base.mul base a3 a4
    let sum1 ← firm.dispute.field.Base.add base sum a5
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::dispute::walk::pads::bundle]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.bundle_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (base : firm.dispute.field.Base) (under : firm.dispute.walk.pads.Under)
  (me : Std.Usize) (own : Slice (Array Std.U64 8#usize))
  (sum : Array Std.U64 8#usize) (slots : (Std.Usize × Std.Usize)) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, sum1) => firm.dispute.walk.pads.bundle_loop.body terms1 base
      under me own slots iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::dispute::walk::pads::bundle]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.bundle
  (terms1 : keys.Terms) (base : firm.dispute.field.Base)
  (under : firm.dispute.walk.pads.Under) (me : Std.Usize)
  (own : Slice (Array Std.U64 8#usize)) :
  Result (Array Std.U64 8#usize)
  := do
  let sum := Array.repeat 8#usize 0#u64
  let l ← firm.dispute.walk.pads.Under.load under
  let i := Slice.len own
  firm.dispute.walk.pads.bundle_loop { start := 0#usize, «end» := i } terms1
    base under me own sum l.ask.slots

/-- [seed_engine::firm::dispute::walk::pads::repeats]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.repeats_loop.body
  (base : firm.dispute.field.Base) (under : firm.dispute.walk.pads.Under)
  (n : Std.Usize) (own : Slice (Array Std.U64 8#usize))
  (before : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) under.all k1
    let i ← Array.index_usize a 2#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) under.all k1
    let i1 ← Array.index_usize a1 3#usize
    let a2 ← Slice.index_usize own k1
    let b ← firm.dispute.walk.agree base a2 before n
    ok (cont (iter1, good && (((i != under.place) || (i1 != under.lane)) ||
      b)))

/-- [seed_engine::firm::dispute::walk::pads::repeats]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.repeats_loop
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (under : firm.dispute.walk.pads.Under) (n : Std.Usize)
  (own : Slice (Array Std.U64 8#usize)) (before : Array Std.U64 8#usize)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.dispute.walk.pads.repeats_loop.body base under
      n own before iter1 good1)
    (iter, good)

/-- [seed_engine::firm::dispute::walk::pads::repeats]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.repeats
  (base : firm.dispute.field.Base) (under : firm.dispute.walk.pads.Under)
  (n : Std.Usize) (own : Slice (Array Std.U64 8#usize))
  (before : Array Std.U64 8#usize) :
  Result Bool
  := do
  let i := Slice.len own
  firm.dispute.walk.pads.repeats_loop { start := 0#usize, «end» := i } base
    under n own before true

/-- [seed_engine::firm::dispute::walk::pads::message]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.message
  (d : firm.dispute.walk.Desk) (under : firm.dispute.walk.pads.Under)
  (me : Std.Usize) (rank : Std.Usize) :
  Result (core.result.Result (store.Data × Std.Usize) Abort)
  := do
  let load ← firm.dispute.walk.pads.Under.load under
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      d.v.plan.steps under.place
  let (v, i, _) := under.carrier
  let s := alloc.vec.Vec.deref v
  let «from» ← program.firm.Plan.load_at d.v.plan s i me
  let v1 ← Slice.index_usize d.log step.round
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) v1 rank
  let i1 ← «from» + load.bytes
  let message ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v2
      { start := «from», «end» := i1 }
  let b ← firm.dispute.asks.packed load
  if b
  then
    let r ← bundle.firm.take d.v.plan.terms load message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (val, load.ask.count))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (store.Data × Std.Usize) (core.convert.FromSame Abort) residual
  else
    let r ← store.Data.decode step.ring step.count message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (val, step.count))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (store.Data × Std.Usize) (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::dispute::walk::pads::equal]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.equal
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (ring : program.Ring)
  (a : firm.dispute.sums.Value T) (b : firm.dispute.sums.Value T) :
  Result Bool
  := do
  let b1 ← program.Ring.whole ring
  if b1
  then fieldWholeInst.same a.whole b.whole
  else
    let i ← firm.dispute.walk.bits ring
    firm.dispute.walk.agree base a.small b.small i

/-- [seed_engine::firm::dispute::walk::pads::before]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.before
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (terms1 : keys.Terms) (under : firm.dispute.walk.pads.Under) (me : Std.Usize)
  (own : Slice (Array Std.U64 8#usize)) (term : firm.dispute.sums.Value T) :
  Result (firm.dispute.sums.Value T)
  := do
  let l ← firm.dispute.walk.pads.Under.load under
  let b ← firm.dispute.asks.packed l
  if b
  then
    let r ← fieldWholeInst.RING
    let b1 ← firm.dispute.field.Base.of terms1 r
    let a ← firm.dispute.walk.pads.bundle terms1 b1 under me own
    let t ←
      fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    ok { small := a, whole := t }
  else ok term

/-- [seed_engine::firm::dispute::walk::pads::hear]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.hear
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (p : (firm.dispute.walk.Desk × firm.dispute.walk.pads.Under))
  (p1 : (Std.Usize × Std.Usize)) (terms1 : Slice (firm.dispute.sums.Value T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (heard : firm.dispute.walk.pads.Heard) :
  Result ((core.result.Result ((alloc.vec.Vec (Array Std.U64 8#usize)) × Bool)
    Abort) × firm.dispute.walk.pads.Heard)
  := do
  let (d, under) := p
  let (me, j) := p1
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of d.v.plan.terms r
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      d.v.plan.steps under.place
  let i ← 1#u32 <<< me
  let i1 ← i - 1#u32
  let i2 ← lift (d.v.plan.parties.preparers &&& i1)
  let i3 ← core.num.U32.count_ones i2
  let rank ← lift (UScalar.cast .Usize i3)
  let r1 ← firm.dispute.field.Reader.new
  let o ← Slice.index_usize answers j
  let answer ← firm.dispute.walk.bytes o
  let i4 := alloc.vec.Vec.len under.all
  let (own, r2) ← firm.dispute.walk.pads.smalls base i4 r1 answer
  let s1 := alloc.vec.Vec.deref own
  let v ← Slice.index_usize terms1 rank
  let sum ←
    firm.dispute.walk.pads.before fieldWholeInst d.v.plan.terms under me s1 v
  let (r3, sum1, heard1) ←
    firm.dispute.walk.pads.add_keys fieldWholeInst (d.v.plan, under, base) p1
      answers r2 sum heard
  let r4 ← firm.dispute.walk.pads.message d under me rank
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r4
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (sent, count) := val
    let shown ←
      firm.dispute.sums.Value.of fieldWholeInst base s.ring sent count
        under.element
    let i5 ← firm.dispute.walk.bits s.ring
    let s2 := alloc.vec.Vec.deref own
    let v1 ← Slice.index_usize terms1 rank
    let b ← firm.dispute.walk.pads.repeats base under i5 s2 v1.small
    let b1 ← firm.dispute.walk.pads.equal fieldWholeInst base s.ring shown sum1
    let b2 ← firm.dispute.field.Reader.ends r3 answer
    ok (core.result.Result.Ok (own, (b && b1) && b2), heard1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r5 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (Array Std.U64 8#usize)) × Bool) (core.convert.FromSame
        Abort) residual
    ok (r5, heard1)

/-- [seed_engine::firm::dispute::walk::pads::hear_all]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.hear_all_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (i : Std.U64)
  (asked : Slice Std.Usize) (terms1 : Slice (firm.dispute.sums.Value T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) (p : program.Plan)
  (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (a1 : Array Std.U8 64#usize)
  (s2 : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (under : firm.dispute.walk.pads.Under)
  (iter : core.ops.range.Range Std.Usize)
  (heard : firm.dispute.walk.pads.Heard)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.walk.pads.Heard × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64
    8#usize))) × Std.U32) ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U64 8#usize))) firm.dispute.Next) ×
    firm.dispute.walk.pads.Heard))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let r ← firm.dispute.walk.named bad
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (done (core.result.Result.Ok parts, heard))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))
          (core.convert.FromSame firm.dispute.Next) residual
      ok (done (r1, heard))
  | some j =>
    let i1 ← Slice.index_usize asked j
    let (r, heard1) ←
      firm.dispute.walk.pads.hear fieldWholeInst
        ({
           v := { plan := p, store := s, rid := a, views := s1, without := i },
           setup := a1,
           log := s2
         }, under) (i1, j) terms1 answers heard
    match r with
    | core.result.Result.Ok p1 =>
      let (own, good) := p1
      let i2 ← lift (UScalar.cast_fromBool .U32 (¬ good))
      let i3 ← Slice.index_usize asked j
      let i4 ← i2 <<< i3
      let bad1 ← lift (bad ||| i4)
      let parts1 ← alloc.vec.Vec.push parts own
      ok (cont (iter1, heard1, parts1, bad1))
    | core.result.Result.Err _ =>
      ok (done (core.result.Result.Err firm.dispute.walk.STUCK, heard1))

/-- [seed_engine::firm::dispute::walk::pads::hear_all]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.hear_all_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (asked : Slice Std.Usize) (terms1 : Slice (firm.dispute.sums.Value T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (heard : firm.dispute.walk.pads.Heard) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (a1 : Array Std.U8 64#usize)
  (s2 : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (under : firm.dispute.walk.pads.Under)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))
  (bad : Std.U32) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64
    8#usize))) firm.dispute.Next) × firm.dispute.walk.pads.Heard)
  := do
  loop
    (fun (iter1, heard1, parts1, bad1) =>
      firm.dispute.walk.pads.hear_all_loop.body fieldWholeInst i asked terms1
      answers p s a s1 a1 s2 under iter1 heard1 parts1 bad1)
    (iter, heard, parts, bad)

/-- [seed_engine::firm::dispute::walk::pads::hear_all]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.hear_all
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (p : (firm.dispute.walk.Desk × firm.dispute.walk.pads.Under))
  (asked : Slice Std.Usize) (terms1 : Slice (firm.dispute.sums.Value T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8)))
  (heard : firm.dispute.walk.pads.Heard) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64
    8#usize))) firm.dispute.Next) × firm.dispute.walk.pads.Heard)
  := do
  let (d, under) := p
  let i := Slice.len asked
  firm.dispute.walk.pads.hear_all_loop fieldWholeInst
    { start := 0#usize, «end» := i } d.v.without asked terms1 answers heard
    d.v.plan d.v.store d.v.rid d.v.views d.setup d.log under (alloc.vec.Vec.new
    (alloc.vec.Vec (Array Std.U64 8#usize))) 0#u32

/-- [seed_engine::firm::dispute::walk::pads::added]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.added_loop.body
  (terms1 : keys.Terms) (base : firm.dispute.field.Base)
  (under : firm.dispute.walk.pads.Under) (panel : Std.U32)
  (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) (k1 : Std.Usize)
  (slot : Std.Usize) (asked : alloc.vec.Vec Std.Usize)
  (slots : (Std.Usize × Std.Usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        asked j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) under.all k1
    let i1 ← Array.index_usize a 0#usize
    let factor ← firm.dispute.walk.pads.indicator terms1 base i slots i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        asked j
    let a1 ← firm.dispute.field.Base.slot base terms1 slot
    let weight ← firm.dispute.field.Base.weight base panel i2 a1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) under.all k1
    let i3 ← Array.index_usize a2 1#usize
    let a3 ← firm.dispute.field.Base.power base i3
    let v ← Slice.index_usize parts j
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) v k1
    let part ← firm.dispute.field.Base.mul base a3 a4
    let a5 ← firm.dispute.field.Base.mul base weight factor
    let a6 ← firm.dispute.field.Base.mul base a5 part
    let sum1 ← firm.dispute.field.Base.add base sum a6
    ok (cont (iter1, sum1))

/-- [seed_engine::firm::dispute::walk::pads::added]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.added_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (base : firm.dispute.field.Base) (under : firm.dispute.walk.pads.Under)
  (panel : Std.U32) (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  (k1 : Std.Usize) (slot : Std.Usize) (asked : alloc.vec.Vec Std.Usize)
  (sum : Array Std.U64 8#usize) (slots : (Std.Usize × Std.Usize)) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, sum1) => firm.dispute.walk.pads.added_loop.body terms1 base
      under panel parts k1 slot asked slots iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::dispute::walk::pads::added]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.added
  (terms1 : keys.Terms) (base : firm.dispute.field.Base)
  (under : firm.dispute.walk.pads.Under) (panel : Std.U32)
  (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  (p : (Std.Usize × Std.Usize)) :
  Result (Array Std.U64 8#usize)
  := do
  let (k1, slot) := p
  let asked ← program.members panel
  let sum := Array.repeat 8#usize 0#u64
  let l ← firm.dispute.walk.pads.Under.load under
  let i := alloc.vec.Vec.len asked
  firm.dispute.walk.pads.added_loop { start := 0#usize, «end» := i } terms1
    base under panel parts k1 slot asked sum l.ask.slots

/-- [seed_engine::firm::dispute::walk::pads::spill]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.spill_loop.body
  (terms1 : keys.Terms) (base : firm.dispute.field.Base)
  (under : firm.dispute.walk.pads.Under) (panel : Std.U32)
  (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) (n : Std.Usize)
  (mine : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let i ← Array.index_usize mine 0#usize
    let sum ←
      firm.dispute.walk.pads.added terms1 base under panel parts (k1, i)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) under.all k1
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqUsize a mine
    if b
    then
      let i1 ← Array.index_usize mine 1#usize
      let i2 ← firm.dispute.field.Base.coordinate base sum i1 n
      if i2 != 0#u64
      then ok (done o)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [seed_engine::firm::dispute::walk::pads::spill]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.spill_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (base : firm.dispute.field.Base) (under : firm.dispute.walk.pads.Under)
  (panel : Std.U32) (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  (n : Std.Usize) (mine : Array Std.Usize 4#usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.pads.spill_loop.body terms1 base under
      panel parts n mine iter1)
    iter

/-- [seed_engine::firm::dispute::walk::pads::spill]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.spill
  (terms1 : keys.Terms) (base : firm.dispute.field.Base)
  (under : firm.dispute.walk.pads.Under) (panel : Std.U32)
  (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) (n : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let mine ← firm.dispute.walk.pads.Under.mine under
  let i ← firm.dispute.walk.pads.Under.count under
  firm.dispute.walk.pads.spill_loop { start := 0#usize, «end» := i } terms1
    base under panel parts n mine

/-- [seed_engine::firm::dispute::walk::pads::parts_on]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.pads.parts_on_loop.body
  (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) (k1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize parts j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) v k1
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::pads::parts_on]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.pads.parts_on_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) (k1 : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.pads.parts_on_loop.body parts k1
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::pads::parts_on]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.parts_on
  (parts : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) (k1 : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let i := Slice.len parts
  firm.dispute.walk.pads.parts_on_loop { start := 0#usize, «end» := i } parts
    k1 (alloc.vec.Vec.new (Array Std.U64 8#usize))

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::Walk<T>}::differ]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Walk.differ
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (under : firm.dispute.walk.pads.Under)
  (other : Option (Std.Usize × firm.dispute.walk.pads.Said ×
  firm.dispute.walk.pads.Said))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  match other with
  | none => ok (firm.dispute.walk.STUCK, self)
  | some t =>
    let (k1, a, b) := t
    let s ← firm.dispute.walk.pads.said answers a
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 ← firm.dispute.walk.pads.said answers b
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        under.sets k1
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← 1#u32 <<< a.by
    let i3 ← 1#u32 <<< b.by
    let i4 ← lift (i2 ||| i3)
    firm.dispute.walk.Walk.quarrel fieldWholeInst self v
      (Array.make 3#usize [ under.place, under.lane, i1 ]) i4 (v1, v2)

/-- [seed_engine::firm::dispute::walk::pads::{seed_engine::firm::dispute::walk::Walk<T>}::padded]:
    Source: 'seed-engine/src/firm/dispute/walk/pads.rs' -/
def _root_.seed_engine.firm.dispute.walk.pads.Walk.padded
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (d : firm.dispute.walk.Desk)
  (cache : firm.dispute.sums.Cache)
  (terms1 : Slice (firm.dispute.sums.Value T))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T))
  := do
  let asked ← program.members self.asked
  let place ← Array.index_usize self.ask.n 0#usize
  let lane ← Array.index_usize self.ask.n 1#usize
  let s := alloc.vec.Vec.deref asked
  let o ← firm.dispute.walk.pads.Under.new d.v.plan place lane s
  let r ← core.option.Option.ok_or o firm.dispute.walk.STUCK
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val.sets
    let v ←
      alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
        firm.dispute.walk.pads.Said.Insts.CoreCloneClone) none i
    let s1 := alloc.vec.Vec.deref asked
    let (r1, heard) ←
      firm.dispute.walk.pads.hear_all fieldWholeInst (d, val) s1 terms1 answers
        { first := v, other := none }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← fieldWholeInst.RING
      let base ← firm.dispute.field.Base.of d.v.plan.terms r2
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) d.v.plan.steps place
      let n ← firm.dispute.walk.bits s2.ring
      let s3 := alloc.vec.Vec.deref val1
      let o1 ←
        firm.dispute.walk.pads.spill d.v.plan.terms base val self.asked s3 n
      match o1 with
      | none =>
        let (n1, self1) ←
          firm.dispute.walk.pads.Walk.differ fieldWholeInst self d.v val
            heard.other answers
        ok (core.result.Result.Ok n1, self1)
      | some k1 =>
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.Usize 4#usize)) val.all k1
        let i1 ← Array.index_usize a 2#usize
        let o2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
            Std.Usize)) cache.lines i1
        let r3 ← core.option.Option.ok_or o2 firm.dispute.walk.STUCK
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s4 := alloc.vec.Vec.deref val1
          let v1 ← firm.dispute.walk.pads.parts_on s4 k1
          let a1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.Usize 4#usize)) val.all k1
          let i2 ← Array.index_usize a1 3#usize
          let (n1, self1) ←
            firm.dispute.walk.Walk.put fieldWholeInst self self.asked
              firm.dispute.asks.ROW
              (Array.make 5#usize [ val2, i2, 0#usize, 0#usize, 0#usize ])
              (firm.dispute.walk.Wait.Part v1)
          ok (core.result.Result.Ok n1, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              firm.dispute.Next (core.convert.FromSame firm.dispute.Next)
              residual
          ok (r4, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
    ok (r1, self)

end seed_engine
