-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::trace::stream]:
    Source: 'seed-engine/src/check/trace.rs' -/
def _root_.seed_engine.check.trace.stream
  (test : program.firm.Test) (step : Std.Usize)
  (views : Slice (Array Std.U8 64#usize)) (without : Std.U64) :
  Result mldsa.keccak.Stream
  := do
  let i ← if step = 0#usize
          then rule.WEIGHTS
          else rule.LEVEL_COINS
  let b ← rule.off without i
  let before ← lift (UScalar.cast_fromBool .Usize b)
  let i1 ← test.weighed + step
  let i2 ← i1 - before
  let a ← Slice.index_usize views i2
  firm.tally.coins a 0#usize test.ring

/-- [seed_engine::check::trace::public]:
    Source: 'seed-engine/src/check/trace.rs' -/
def _root_.seed_engine.check.trace.public
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (test : program.firm.Test) (views : Slice (Array Std.U8 64#usize))
  (without : Std.U64) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize))
  := do
  let s ← check.trace.stream test 0#usize views without
  let (p, _) ← check.slots.weights BigInst plan test s without
  ok p

/-- [seed_engine::check::trace::end]:
    Source: 'seed-engine/src/check/trace.rs' -/
def _root_.seed_engine.check.trace.end
  {T : Type} (BigInst : check.Big T) (side : check.Side T) (which : Std.Usize)
  :
  Result T
  := do
  match which.val with
  | 0 => ok side.z
  | _ =>
    let b ← alloc.vec.Vec.is_empty Global side.x
    if b
    then
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    else
      match which.val with
      | 1 =>
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          side.x 0#usize
      | _ =>
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          side.y 0#usize

/-- [seed_engine::check::trace::ends]: loop body 0:
    Source: 'seed-engine/src/check/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.trace.ends_loop.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (which : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ← Slice.index_usize sides s
    let t ← check.trace.end BigInst s1 which
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [seed_engine::check::trace::ends]: loop 0:
    Source: 'seed-engine/src/check/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.check.trace.ends_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (sides : Slice (check.Side T)) (which : Std.Usize) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => check.trace.ends_loop.body BigInst sides which iter1
      out1)
    (iter, out)

/-- [seed_engine::check::trace::ends]:
    Source: 'seed-engine/src/check/trace.rs' -/
def _root_.seed_engine.check.trace.ends
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (which : Std.Usize) :
  Result store.Data
  := do
  let i := Slice.len sides
  let out := alloc.vec.Vec.with_capacity T i
  let i1 := Slice.len sides
  let out1 ←
    check.trace.ends_loop BigInst { start := 0#usize, «end» := i1 } sides which
      out
  BigInst.WholeInst.wrap out1

/-- [seed_engine::check::trace::read]:
    Source: 'seed-engine/src/check/trace.rs' -/
def _root_.seed_engine.check.trace.read
  (spread : check.slots.Spread) (which : Std.Usize) : Result store.Data := do
  match spread with
  | check.slots.Sides.K s =>
    let s1 := alloc.vec.Vec.deref s
    check.trace.ends k.K.Insts.Seed_engineCheckBig s1 which
  | check.slots.Sides.F s =>
    let s1 := alloc.vec.Vec.deref s
    check.trace.ends fq.F.Insts.Seed_engineCheckBig s1 which
  | check.slots.Sides.P s =>
    let s1 := alloc.vec.Vec.deref s
    check.trace.ends fp.P.Insts.Seed_engineCheckBig s1 which
  | check.slots.Sides.L s =>
    let s1 := alloc.vec.Vec.deref s
    check.trace.ends lam.Lam.Insts.Seed_engineCheckBig s1 which

/-- [seed_engine::check::trace::levels]: loop body 0:
    Source: 'seed-engine/src/check/trace.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.trace.levels_loop.body
  (views : Slice (Array Std.U8 64#usize)) (me : Std.Usize) (without : Std.U64)
  (plan : program.Plan) (test : program.firm.Test) (store1 : store.Store)
  (iter : core.ops.range.Range Std.Usize) (spread : check.slots.Spread)
  (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.slots.Spread ×
    (alloc.vec.Vec store.Data)) ((alloc.vec.Vec store.Data) ×
    check.slots.Spread))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, spread))
  | some level =>
    let d ← check.slots.Spread.values spread plan test store1 level me
    let out1 ← alloc.vec.Vec.push out d
    let i ← level + 1#usize
    let s ← check.trace.stream test i views without
    let (_, spread1, _) ←
      check.slots.Spread.fold spread plan test store1 level s
    ok (cont (iter1, spread1, out1))

/-- [seed_engine::check::trace::levels]: loop 0:
    Source: 'seed-engine/src/check/trace.rs' -/
@[rust_loop]
def _root_.seed_engine.check.trace.levels_loop
  (iter : core.ops.range.Range Std.Usize) (spread : check.slots.Spread)
  (views : Slice (Array Std.U8 64#usize)) (me : Std.Usize) (without : Std.U64)
  (plan : program.Plan) (test : program.firm.Test) (store1 : store.Store)
  (out : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × check.slots.Spread)
  := do
  loop
    (fun (iter1, spread1, out1) => check.trace.levels_loop.body views me
      without plan test store1 iter1 spread1 out1)
    (iter, spread, out)

/-- [seed_engine::check::trace::levels]:
    Source: 'seed-engine/src/check/trace.rs' -/
def _root_.seed_engine.check.trace.levels
  (spread : check.slots.Spread)
  (t : (program.Plan × program.firm.Test × store.Store)) (count : Std.Usize)
  (views : Slice (Array Std.U8 64#usize)) (p : (Std.Usize × Std.U64)) :
  Result ((alloc.vec.Vec store.Data) × check.slots.Spread)
  := do
  let (plan, test, store1) := t
  let (me, without) := p
  check.trace.levels_loop { start := 0#usize, «end» := count } spread views me
    without plan test store1 (alloc.vec.Vec.new store.Data)

/-- [seed_engine::check::trace::replay]:
    Source: 'seed-engine/src/check/trace.rs' -/
def _root_.seed_engine.check.trace.replay
  (plan : program.Plan) (test : program.firm.Test)
  (p : (store.Store × store.Data)) (views : Slice (Array Std.U8 64#usize))
  (p1 : (Std.Usize × Std.U64)) :
  Result check.trace.Replay
  := do
  let (store1, gap) := p
  let (me, without) := p1
  let s ← check.trace.stream test 0#usize views without
  let (spread, _) ← check.slots.Spread.new plan test store1 s without
  let first ← check.trace.read spread 0#usize
  let i := alloc.vec.Vec.len test.levels
  let (levels, spread1) ←
    check.trace.levels spread (plan, test, store1) i views p1
  let rows ←
    match spread1 with
    | check.slots.Sides.K s1 =>
      do
      let s2 := alloc.vec.Vec.deref s1
      let (_, v) ←
        check.slots.tested k.K.Insts.Seed_engineCheckBig s2 plan test store1
      k.K.Insts.Seed_engineCheckWhole.wrap v
    | check.slots.Sides.F s1 =>
      do
      let s2 := alloc.vec.Vec.deref s1
      let (_, v) ←
        check.slots.tested fq.F.Insts.Seed_engineCheckBig s2 plan test store1
      fq.F.Insts.Seed_engineCheckWhole.wrap v
    | check.slots.Sides.P s1 =>
      do
      let s2 := alloc.vec.Vec.deref s1
      let (_, v) ←
        check.slots.tested fp.P.Insts.Seed_engineCheckBig s2 plan test store1
      fp.P.Insts.Seed_engineCheckWhole.wrap v
    | check.slots.Sides.L s1 =>
      do
      let s2 := alloc.vec.Vec.deref s1
      let (_, v) ←
        check.slots.tested lam.Lam.Insts.Seed_engineCheckBig s2 plan test
          store1
      ok (store.Data.L v)
  let terms1 ← check.slots.Spread.terms spread1 plan test store1 me gap
  let d ← check.trace.read spread1 1#usize
  let d1 ← check.trace.read spread1 2#usize
  ok { first, x := d, y := d1, levels, rows, terms := terms1 }

end seed_engine
