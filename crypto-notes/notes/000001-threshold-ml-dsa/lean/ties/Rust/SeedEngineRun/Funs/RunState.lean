-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRun.Types
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::run::firm::{seed_engine::run::Run}::stop_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.stop_firm (self : run.Run) : Result run.Run := do
  match self.firm with
  | none => ok self
  | some state =>
    let v ← alloc.vec.Vec.clear Global state.spreads
    let a ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) state.coins
    ok
      {
        self
          with
          firm :=
            (some
              {
                state
                  with
                  crew := none, coins := a, pending := none, spreads := v
              })
      }

/-- [seed_engine::run::{impl core::cmp::PartialEq<seed_engine::run::Stage> for seed_engine::run::Stage}::eq]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : run.Stage) (other : run.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::state]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.state (self : run.Run) : Result run.firm.State := do
  match self.firm with
  | none => fail panic
  | some state => ok state

/-- [seed_engine::run::firm::{seed_engine::run::Run}::phase]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.phase (self : run.Run) : Result run.firm.Phase := do
  let b ← run.Stage.Insts.CoreCmpPartialEqStage.eq self.stage run.Stage.Stopped
  if b
  then ok run.firm.Phase.Stopped
  else let s ← run.firm.Run.state self
       ok s.phase

/-- [seed_engine::run::firm::{impl core::cmp::PartialEq<seed_engine::run::firm::Phase> for seed_engine::run::firm::Phase}::eq]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq
  (self : run.firm.Phase) (other : run.firm.Phase) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [seed_engine::run::firm::{impl core::cmp::PartialEq<seed_engine::run::firm::Phase> for seed_engine::run::firm::Phase}]
    Source: 'seed-engine/src/run/firm.rs' -/
@[reducible]
impl_def run.firm.Phase.Insts.CoreCmpPartialEqPhase : core.cmp.PartialEq
  run.firm.Phase run.firm.Phase := {
  eq := run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq
  ne := core.cmp.PartialEq.ne.trait_default
    run.firm.Phase.Insts.CoreCmpPartialEqPhase
}

/-- [seed_engine::run::{seed_engine::run::Run}::holds]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.holds (self : run.Run) (rule1 : Std.U64) : Result Bool := do
  let b ← rule.off self.without rule1
  ok (¬ b)

/-- [seed_engine::run::firm::{impl core::clone::Clone for seed_engine::run::firm::Phase}::clone]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Phase.Insts.CoreCloneClone.clone
  (self : run.firm.Phase) : Result run.firm.Phase := do
  ok self

/-- Trait implementation: [seed_engine::run::firm::{impl core::clone::Clone for seed_engine::run::firm::Phase}]
    Source: 'seed-engine/src/run/firm.rs' -/
@[reducible]
def _root_.seed_engine.run.firm.Phase.Insts.CoreCloneClone : core.clone.Clone run.firm.Phase := {
  clone := run.firm.Phase.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::run::firm::{impl core::marker::Copy for seed_engine::run::firm::Phase}]
    Source: 'seed-engine/src/run/firm.rs' -/
@[reducible]
def _root_.seed_engine.run.firm.Phase.Insts.CoreMarkerCopy : core.marker.Copy run.firm.Phase := {
  cloneInst := run.firm.Phase.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::run::firm::{impl core::marker::StructuralPartialEq for seed_engine::run::firm::Phase}]
    Source: 'seed-engine/src/run/firm.rs' -/
@[reducible]
def _root_.seed_engine.run.firm.Phase.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq run.firm.Phase := {
}

/-- [seed_engine::run::firm::{impl core::cmp::Eq for seed_engine::run::firm::Phase}::assert_fields_are_eq]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Phase.Insts.CoreCmpEq.assert_fields_are_eq
  (self : run.firm.Phase) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::run::firm::{impl core::cmp::Eq for seed_engine::run::firm::Phase}]
    Source: 'seed-engine/src/run/firm.rs' -/
@[reducible]
def _root_.seed_engine.run.firm.Phase.Insts.CoreCmpEq : core.cmp.Eq run.firm.Phase := {
  partialEqInst := run.firm.Phase.Insts.CoreCmpPartialEqPhase
  assert_fields_are_eq := run.firm.Phase.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::run::firm::weigh]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.weigh_loop.body
  (plan : program.Plan) (store1 : store.Store) (check1 : Std.Usize)
  (done1 : Std.Usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (state : run.firm.State) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.firm.State)
    run.firm.State)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some ring =>
    let s ← program.firm.Plan.tallies plan
    let t ← Slice.index_usize s check1
    let test ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Test) t.tests ring
    if test.weighed = done1
    then
      let b : Bool ←
        if done1 > 0#usize
        then do
             let i ← rule.WEIGHTS
             rule.off without i
        else ok false
      let before ← lift (UScalar.cast_fromBool .Usize b)
      let i ← done1 - before
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) state.views i
      let coins ← firm.tally.coins a check1 test.ring
      let (s1, _) ← check.slots.Spread.new plan test store1 coins without
      let v ← alloc.vec.Vec.push state.spreads (check1, ring, s1)
      ok (cont (iter1, { state with spreads := v }))
    else ok (cont (iter1, state))

/-- [seed_engine::run::firm::weigh]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (state : run.firm.State)
  (plan : program.Plan) (store1 : store.Store) (check1 : Std.Usize)
  (done1 : Std.Usize) (without : Std.U64) :
  Result run.firm.State
  := do
  loop
    (fun (iter1, state1) => run.firm.weigh_loop.body plan store1 check1 done1
      without iter1 state1)
    (iter, state)

/-- [seed_engine::run::firm::weigh]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.weigh
  (state : run.firm.State) (plan : program.Plan) (store1 : store.Store)
  (p : (Std.Usize × Std.Usize)) (without : Std.U64) :
  Result run.firm.State
  := do
  let (check1, done1) := p
  let s ← program.firm.Plan.tallies plan
  let t ← Slice.index_usize s check1
  let i := alloc.vec.Vec.len t.tests
  run.firm.weigh_loop { start := 0#usize, «end» := i } state plan store1 check1
    done1 without

/-- [seed_engine::run::firm::cut_all]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.cut_all_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (all : Slice lam.Lam)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (l, index_mut_back) ← Slice.index_mut_usize all i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut l)
    let s1 ← lifts.cut s n
    let a := to_slice_mut_back s1
    let s2 := index_mut_back a
    ok (cont (iter1, s2))

/-- [seed_engine::run::firm::cut_all]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.cut_all_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice lam.Lam) (n : Std.Usize)
  :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, all1) => run.firm.cut_all_loop.body n iter1 all1)
    (iter, all)

/-- [seed_engine::run::firm::cut_all]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.cut_all
  (all : Slice lam.Lam) (n : Std.Usize) : Result (Slice lam.Lam) := do
  let i := Slice.len all
  run.firm.cut_all_loop { start := 0#usize, «end» := i } all n

/-- [seed_engine::run::firm::cut]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.cut
  (x : store.Data) (ring : program.Ring) : Result store.Data := do
  match x with
  | store.Data.None => ok store.Data.None
  | store.Data.Words _ => ok x
  | store.Data.Residues _ => ok x
  | store.Data.K _ => ok x
  | store.Data.F _ => ok x
  | store.Data.Wide _ => ok x
  | store.Data.L all =>
    match ring with
    | program.Ring.Bit => ok x
    | program.Ring.Residue => ok x
    | program.Ring.K => ok x
    | program.Ring.F => ok x
    | program.Ring.Z _ => ok x
    | program.Ring.L n =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
      let s1 ← run.firm.cut_all s n
      let all1 := deref_mut_back s1
      ok (store.Data.L all1)
    | program.Ring.P => ok x
    | program.Ring.Six => ok x
    | program.Ring.Short => ok x
    | program.Ring.P26 => ok x
    | program.Ring.Large => ok x
    | program.Ring.Large6 => ok x
  | store.Data.Six _ => ok x
  | store.Data.P _ => ok x
  | store.Data.Large _ => ok x

/-- [seed_engine::run::firm::hand]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.hand_loop.body
  (plan : program.Plan) (r : program.Ring)
  (v : alloc.vec.Vec program.firm.Last) (spread : check.slots.Spread)
  (done1 : Std.Usize) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some k1 =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v k1
    let i ← program.Plan.round plan l.place
    let i1 ← done1 + 1#usize
    if i = i1
    then
      let i2 := l.place
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps i2
      let i3 ← s.senders >>> me
      let i4 ← lift (i3 &&& 1#u32)
      if i4 = 1#u32
      then
        let l1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.firm.Last) v k1
        let d ← check.slots.Spread.left spread l1.slot
        let d1 ← run.firm.cut d r
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store1.handed i2
        let v1 := index_mut_back d1
        ok (cont (iter1, { store1 with handed := v1 }))
      else ok (cont (iter1, store1))
    else ok (cont (iter1, store1))

/-- [seed_engine::run::firm::hand]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.hand_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (r : program.Ring) (v : alloc.vec.Vec program.firm.Last)
  (spread : check.slots.Spread) (store1 : store.Store) (done1 : Std.Usize)
  (me : Std.Usize) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2) => run.firm.hand_loop.body plan r v spread done1 me
      iter1 store2)
    (iter, store1)

/-- [seed_engine::run::firm::hand]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.hand
  (plan : program.Plan) (test : program.firm.Test)
  (spread : check.slots.Spread) (store1 : store.Store)
  (p : (Std.Usize × Std.Usize)) :
  Result store.Store
  := do
  let (done1, me) := p
  let level ← done1 - test.weighed
  let i := alloc.vec.Vec.len test.levels
  let store2 ←
    if level < i
    then
      do
      let d ← check.slots.Spread.values spread plan test store1 level me
      let d1 ← run.firm.cut d test.ring
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Place) test.levels level
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store1.handed p1
      let v := index_mut_back d1
      ok { store1 with handed := v }
    else ok store1
  let i1 := alloc.vec.Vec.len test.lasts
  run.firm.hand_loop { start := 0#usize, «end» := i1 } plan test.ring
    test.lasts spread store2 done1 me

/-- Trait implementation: [seed_engine::run::{impl core::cmp::PartialEq<seed_engine::run::Stage> for seed_engine::run::Stage}]
    Source: 'seed-engine/src/run.rs' -/
@[reducible]
impl_def run.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq run.Stage
  run.Stage := {
  eq := run.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    run.Stage.Insts.CoreCmpPartialEqStage
}

/-- [seed_engine::run::firm::{seed_engine::run::Run}::prepare_firm]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.prepare_firm_loop0.body
  (plan : program.Plan) (done1 : Std.Usize) (s : store.Store) (i : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (state : run.firm.State) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.firm.State)
    run.firm.State)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some check1 =>
    let state1 ← run.firm.weigh state plan s (check1, done1) i
    ok (cont (iter1, state1))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::prepare_firm]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.prepare_firm_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (done1 : Std.Usize) (s : store.Store) (i : Std.U64) (state : run.firm.State)
  :
  Result run.firm.State
  := do
  loop
    (fun (iter1, state1) => run.firm.Run.prepare_firm_loop0.body plan done1 s i
      iter1 state1)
    (iter, state)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::prepare_firm]: loop body 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.prepare_firm_loop1.body
  (plan : program.Plan) (me : Std.Usize) (done1 : Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 ← program.firm.Plan.tallies plan
    let (i1, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × check.slots.Spread)) v i
    let t ← Slice.index_usize s1 i1
    let (_, i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × check.slots.Spread)) v i
    let test ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Test) t.tests i2
    let (_, _, s2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × check.slots.Spread)) v i
    let s3 ← run.firm.hand plan test s2 s (done1, me)
    ok (cont (iter1, s3))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::prepare_firm]: loop 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.prepare_firm_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (me : Std.Usize) (done1 : Std.Usize) (s : store.Store)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)) :
  Result store.Store
  := do
  loop
    (fun (iter1, s1) => run.firm.Run.prepare_firm_loop1.body plan me done1 v
      iter1 s1)
    (iter, s)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::prepare_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.prepare_firm (self : run.Run) : Result run.Run := do
  match self.firm with
  | none => ok self
  | some state =>
    let s ← program.firm.Plan.tallies self.plan
    let i := Slice.len s
    let state1 ←
      run.firm.Run.prepare_firm_loop0 { start := 0#usize, «end» := i }
        self.plan self.done self.store self.without state
    let i1 := alloc.vec.Vec.len state1.spreads
    let s1 ←
      run.firm.Run.prepare_firm_loop1 { start := 0#usize, «end» := i1 }
        self.plan self.me self.done self.store state1.spreads
    ok { self with store := s1, firm := (some state1) }

end seed_engine
