-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSlots.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::ring::firm::pairs_of]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.pairs_of
  (x : Slice (Array Std.U32 256#usize)) (y : Slice (Array Std.U32 256#usize))
  (b : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  check.ring.pairs U32.Insts.Seed_engineLamWord x y b

/-- [seed_engine::check::ring::firm::basis_at]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.basis_at
  (b : Std.Usize) («at» : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let v ← check.ring.denominators U32.Insts.Seed_engineLamWord b 32#usize
  let s := alloc.vec.Vec.deref v
  check.ring.basis U32.Insts.Seed_engineLamWord s «at»

/-- [seed_engine::check::ring::firm::node_at]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.node_at
  (m : Std.Usize) : Result (Array Std.U32 256#usize) := do
  check.ring.node U32.Insts.Seed_engineLamWord m

/-- [seed_engine::check::ring::firm::powers]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.firm.powers_loop.body
  (all : alloc.vec.Vec lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) all c
    let s ← lift (Array.to_slice l)
    let a ← lam.read U32.Insts.Seed_engineLamWord s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::firm::powers]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.firm.powers_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec lam.Lam)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.firm.powers_loop.body all iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::firm::powers]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.powers
  (e : small.Small) : Result (alloc.vec.Vec (Array Std.U32 256#usize)) := do
  let all ← lam.Lam.basis e
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) e.m
  check.ring.firm.powers_loop { start := 0#usize, «end» := e.m } all out

/-- [seed_engine::check::ring::firm::side]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.side
  (e : small.Small) (weights : alloc.vec.Vec (Array Std.U32 256#usize))
  (entries : Slice check.Entry) (room : Std.Usize) :
  Result (check.ring.Side Std.U32)
  := do
  let x := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) room
  let y := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) room
  let z ← lam.zero U32.Insts.Seed_engineLamWord
  let powers ← check.ring.firm.powers e
  let entries1 ←
    alloc.slice.Slice.to_vec check.Entry.Insts.CoreCloneClone entries
  ok
    {
      n := 32#usize,
      e,
      powers,
      weights,
      entries := entries1,
      x,
      y,
      z,
      others := (alloc.vec.Vec.new (Array Std.U32 256#usize))
    }

/-- [seed_engine::check::ring::firm::spread_of]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.spread_of
  (e : small.Small) (store1 : store.Store)
  (p : ((Slice check.Entry) × (alloc.vec.Vec (Array Std.U32 256#usize))))
  («at» : Slice (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 256#usize)))
  := do
  let (entries, w) := p
  let i := Slice.len entries
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let len ← 256#usize * i1
  let x := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) len
  let y := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) len
  let s ← check.ring.firm.side e w entries 0#usize
  check.ring.Side.spread_out U32.Insts.Seed_engineLamWord s store1 «at» x y

/-- [seed_engine::check::ring::firm::cross_of]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.cross_of
  (e : small.Small) (store1 : store.Store) (entries : Slice check.Entry)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let s ← check.ring.firm.side e w entries 0#usize
  check.ring.Side.cross U32.Insts.Seed_engineLamWord s store1

/-- [seed_engine::check::ring::firm::star_of]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.star_of
  (e : small.Small) (store1 : store.Store)
  (star : (program.Wire × program.Wire))
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 256#usize)))
  := do
  let s ← lift (Array.to_slice (Std.Array.empty check.Entry))
  let (_, w1) := star
  let d ← store.Store.point store1 w1
  let s1 ← store.Data.wide d
  let i := Slice.len s1
  let i1 ← i / e.m
  let side ← check.ring.firm.side e w s i1
  let side1 ←
    check.ring.Side.star U32.Insts.Seed_engineLamWord side store1 star 0#usize
  let (v, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U32
      256#usize)) side1.x
  let (v1, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U32
      256#usize)) side1.y
  ok (v, v1)

/-- [seed_engine::check::ring::firm::rows_of]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.firm.rows_of
  (e : small.Small) (store1 : store.Store) (line : program.Line)
  (weights : Slice (Array Std.U32 256#usize)) (all : Bool) :
  Result (Array Std.U32 256#usize)
  := do
  let sums ← check.ring.Sums.new U32.Insts.Seed_engineLamWord e.m
  let sums1 ←
    check.ring.rows U32.Insts.Seed_engineLamWord e store1 line weights all sums
  let r ← lam.eight.Room.new U32.Insts.Seed_engineLamWord
  let v ← check.ring.firm.powers e
  let s := alloc.vec.Vec.deref v
  let (a, _, _) ← check.ring.Sums.total U32.Insts.Seed_engineLamWord sums1 r s
  ok a

end seed_engine
