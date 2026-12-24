-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSlots.Types
import Rust.SeedEngineSlots.Funs.CheckLam
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::k::K}::weight]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckSlotsWeighed.weight
  (terms1 : keys.Terms) (panel : Std.U32) (j : Std.Usize) (slot : Std.Usize) :
  Result k.K
  := do
  let s ← keys.Terms.small terms1
  let s1 ← keys.Terms.small terms1
  let i ← keys.Terms.slot terms1 slot
  let i1 ← small.Small.lagrange_at s1 panel j i
  k.K.embed s i1

/-- Trait implementation: [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::k::K}]
    Source: 'seed-engine/src/check/slots.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.Seed_engineCheckSlotsWeighed : check.slots.Weighed k.K := {
  BigInst := k.K.Insts.Seed_engineCheckBig
  weight := k.K.Insts.Seed_engineCheckSlotsWeighed.weight
}

/-- [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::fq::F}::weight]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckSlotsWeighed.weight
  (t : keys.Terms) (panel : Std.U32) (j : Std.Usize) (slot : Std.Usize) :
  Result fq.F
  := do
  let i ← fq.lagrange_at panel j slot
  fq.F.embed i

/-- Trait implementation: [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::fq::F}]
    Source: 'seed-engine/src/check/slots.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckSlotsWeighed : check.slots.Weighed fq.F := {
  BigInst := fq.F.Insts.Seed_engineCheckBig
  weight := fq.F.Insts.Seed_engineCheckSlotsWeighed.weight
}

/-- [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::fp::P}::weight]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckSlotsWeighed.weight
  (t : keys.Terms) (panel : Std.U32) (j : Std.Usize) (slot : Std.Usize) :
  Result fp.P
  := do
  let i ← fp.lagrange_at panel j slot
  fp.P.embed i

/-- Trait implementation: [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::fp::P}]
    Source: 'seed-engine/src/check/slots.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckSlotsWeighed : check.slots.Weighed fp.P := {
  BigInst := fp.P.Insts.Seed_engineCheckBig
  weight := fp.P.Insts.Seed_engineCheckSlotsWeighed.weight
}

/-- [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::lam::Lam}::weight]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckSlotsWeighed.weight
  (terms1 : keys.Terms) (panel : Std.U32) (j : Std.Usize) (slot : Std.Usize) :
  Result lam.Lam
  := do
  let e ← keys.Terms.small terms1
  let v ← lam.Lam.basis e
  let s := alloc.vec.Vec.deref v
  let i ← keys.Terms.slot terms1 slot
  let a ← gr.lagrange e panel j i
  lam.Lam.embed s a 32#usize

/-- Trait implementation: [seed_engine::check::slots::{impl seed_engine::check::slots::Weighed for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/check/slots.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckSlotsWeighed : check.slots.Weighed lam.Lam
  := {
  BigInst := lam.Lam.Insts.Seed_engineCheckBig
  weight := lam.Lam.Insts.Seed_engineCheckSlotsWeighed.weight
}

/-- [seed_engine::check::slots::draw]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.draw
  {T : Type} (BigInst : check.Big T) (line : program.Line) (count : Std.Usize)
  (ring : program.Ring) (coins : mldsa.keccak.Stream) (without : Std.U64)
  (weights : alloc.vec.Vec T) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec T))
  := do
  let start := alloc.vec.Vec.len weights
  let (coins1, weights1) ← BigInst.WholeInst.draw_many coins count weights
  let i ← rule.ROW_WEIGHTS
  let i1 ← lift (i ||| line.rule)
  let b ← rule.off without i1
  let weights2 ←
    if b
    then
      do
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          T) weights1 { start }
      let i2 ← lift (without &&& line.rule)
      let i3 ← lift (UScalar.cast_fromBool .Usize (i2 = 0#u64))
      let t ← BigInst.WholeInst.node i3
      let s1 ←
        core.slice.Slice.fill BigInst.WholeInst.coremarkerCopyInst.cloneInst s
          t
      ok (index_mut_back s1)
    else ok weights1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      weights2 { start }
  let s1 ← BigInst.lower s line.ring ring
  let weights3 := index_mut_back s1
  ok (coins1, weights3)

/-- [seed_engine::check::slots::weights]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.weights_loop0.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan) (r : program.Ring)
  (v : alloc.vec.Vec Std.Usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)) (program.Plan ×
    mldsa.keccak.Stream × (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, coins, weights, starts))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 := alloc.vec.Vec.len weights
    let starts1 ← alloc.vec.Vec.push starts i2
    let i3 ← BigInst.PACK
    let i4 ← program.Line.groups line i3
    let (coins1, weights1) ←
      check.slots.draw BigInst line i4 r coins without weights
    ok (cont (iter1, coins1, weights1, starts1))

/-- [seed_engine::check::slots::weights]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.weights_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (coins : mldsa.keccak.Stream) (without : Std.U64) (weights : alloc.vec.Vec T)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (program.Plan × mldsa.keccak.Stream × (alloc.vec.Vec T) ×
    (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, coins1, weights1, starts1) => check.slots.weights_loop0.body
      BigInst plan r v without iter1 coins1 weights1 starts1)
    (iter, coins, weights, starts)

/-- [seed_engine::check::slots::weights]: loop body 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.weights_loop1.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan) (r : program.Ring)
  (v : alloc.vec.Vec Std.Usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)) (mldsa.keccak.Stream ×
    (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, weights, starts))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 := alloc.vec.Vec.len weights
    let starts1 ← alloc.vec.Vec.push starts i2
    let (coins1, weights1) ←
      check.slots.draw BigInst line line.count r coins without weights
    ok (cont (iter1, coins1, weights1, starts1))

/-- [seed_engine::check::slots::weights]: loop 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.weights_loop1
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (coins : mldsa.keccak.Stream) (without : Std.U64) (weights : alloc.vec.Vec T)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, coins1, weights1, starts1) => check.slots.weights_loop1.body
      BigInst plan r v without iter1 coins1 weights1 starts1)
    (iter, coins, weights, starts)

/-- [seed_engine::check::slots::weights]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.weights
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (test : program.firm.Test) (coins : mldsa.keccak.Stream) (without : Std.U64)
  :
  Result (((alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)) ×
    mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len test.small
  let (plan1, coins1, weights, starts) ←
    check.slots.weights_loop0 BigInst { start := 0#usize, «end» := i } plan
      test.ring test.small coins without (alloc.vec.Vec.new T)
      (alloc.vec.Vec.new Std.Usize)
  let i1 := alloc.vec.Vec.len test.whole
  let (coins2, weights1, starts1) ←
    check.slots.weights_loop1 BigInst { start := 0#usize, «end» := i1 } plan1
      test.ring test.whole coins1 without weights starts
  ok ((weights1, starts1), coins2)

/-- [seed_engine::check::slots::add_lasts]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.add_lasts_loop.body
  {T : Type} (BigInst : check.Big T) (v : alloc.vec.Vec program.firm.Last)
  (store1 : store.Store) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (check.Side T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (check.Side
    T))) (Slice (check.Side T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let d ← store.Store.point store1 l1.mask
    let s ← BigInst.WholeInst.of d
    let mask ← Slice.index_usize s 0#usize
    let i1 ← rule.LAST_MASK
    let b ← rule.off without i1
    let mask1 ←
      if b
      then
        BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
      else ok mask
    let (s1, index_mut_back) ← Slice.index_mut_usize out l.slot
    let v1 ← alloc.vec.Vec.push s1.x mask1
    let out1 := index_mut_back { s1 with x := v1 }
    let (s2, index_mut_back1) ← Slice.index_mut_usize out1 l.slot
    let t ←
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let v2 ← alloc.vec.Vec.push s2.y t
    let s3 := index_mut_back1 { s2 with y := v2 }
    ok (cont (iter1, s3))

/-- [seed_engine::check::slots::add_lasts]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.add_lasts_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (check.Side T)) (v : alloc.vec.Vec program.firm.Last)
  (store1 : store.Store) (without : Std.U64) :
  Result (Slice (check.Side T))
  := do
  loop
    (fun (iter1, out1) => check.slots.add_lasts_loop.body BigInst v store1
      without iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::add_lasts]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.add_lasts
  {T : Type} (BigInst : check.Big T) (out : Slice (check.Side T))
  (test : program.firm.Test) (store1 : store.Store) (without : Std.U64) :
  Result (Slice (check.Side T))
  := do
  let i := alloc.vec.Vec.len test.lasts
  check.slots.add_lasts_loop BigInst { start := 0#usize, «end» := i } out
    test.lasts store1 without

/-- [seed_engine::check::slots::add_dot]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.add_dot
  {T : Type} (BigInst : check.Big T) (side : check.Side T)
  (plan : program.Plan) (store1 : store.Store) (line : program.Line)
  (w : Slice T) :
  Result (check.Side T)
  := do
  let b := core.option.Option.is_some line.dot
  if b
  then
    let (linear, v, v1) ← BigInst.joined plan store1 line w side.x side.y
    let t ← BigInst.WholeInst.minus side.z linear
    ok { side with x := v, y := v1, z := t }
  else ok side

/-- [seed_engine::check::slots::add_products]: loop body 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.add_products_loop0_loop0.body
  {T : Type} (BigInst : check.Big T) (store1 : store.Store) (w : Slice T)
  (left : program.Wire) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let t ← Slice.index_usize w l
    let d ← store.Store.point store1 left
    let s ← BigInst.WholeInst.of d
    let t1 ← Slice.index_usize s l
    let t2 ← BigInst.WholeInst.times t t1
    let x1 ← alloc.vec.Vec.push x t2
    ok (cont (iter1, x1))

/-- [seed_engine::check::slots::add_products]: loop 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.add_products_loop0_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (w : Slice T) (x : alloc.vec.Vec T)
  (left : program.Wire) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, x1) => check.slots.add_products_loop0_loop0.body BigInst
      store1 w left iter1 x1)
    (iter, x)

/-- [seed_engine::check::slots::add_products]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.add_products_loop0.body
  {T : Type} (BigInst : check.Big T) (store1 : store.Store) (i : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Slice T)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec T)
  (y : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) ((alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let x1 ←
      check.slots.add_products_loop0_loop0 BigInst
        { start := 0#usize, «end» := i } store1 w x left
    let d ← store.Store.point store1 right
    let s ← BigInst.WholeInst.of d
    let y1 ←
      alloc.vec.Vec.extend_from_slice
        BigInst.WholeInst.coremarkerCopyInst.cloneInst y s
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::slots::add_products]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.add_products_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (i : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Slice T)
  (x : alloc.vec.Vec T) (y : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, x1, y1) => check.slots.add_products_loop0.body BigInst store1
      i v w iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::slots::add_products]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.add_products
  {T : Type} (BigInst : check.Big T) (store1 : store.Store)
  (line : program.Line) (w : Slice T) (x : alloc.vec.Vec T)
  (y : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  let i := alloc.vec.Vec.len line.form.products
  check.slots.add_products_loop0 BigInst { start := 0#usize, «end» := i }
    store1 line.count line.form.products w x y

/-- [seed_engine::check::slots::own_whole]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.own_whole
  {T : Type} (BigInst : check.Big T) (side : check.Side T)
  (store1 : store.Store) (line : program.Line) (w : Slice T) :
  Result (check.Side T)
  := do
  let (side1, o) ←
    match line.form.linear with
    | none => ok (side, none)
    | some a =>
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice T) w
          { «end» := line.count }
      let d ← store.Store.point store1 a
      let s1 ← BigInst.WholeInst.of d
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice T) s1
          { «end» := line.count }
      let t ← BigInst.WholeInst.dot s s2
      let t1 ← BigInst.WholeInst.minus side.z t
      ok ({ side with z := t1 }, line.form.linear)
  let (side2, o1) ←
    match line.wire with
    | none => ok (side1, none)
    | some a =>
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice T) w
          { «end» := line.count }
      let d ← store.Store.point store1 a
      let s1 ← BigInst.WholeInst.of d
      let t ← BigInst.WholeInst.dot s s1
      let t1 ← BigInst.WholeInst.plus side1.z t
      ok ({ side1 with z := t1 }, line.wire)
  let (side3, o2) ←
    match line.public with
    | none => ok (side2, none)
    | some a =>
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice T) w
          { «end» := line.count }
      let d ← store.Store.public store1 a
      let s1 ← BigInst.WholeInst.of d
      let t ← BigInst.WholeInst.dot s s1
      let t1 ← BigInst.WholeInst.plus side2.z t
      ok ({ side2 with z := t1 }, line.public)
  let (v, v1) ←
    check.slots.add_products BigInst store1
      {
        line
          with
          form := { line.form with linear := o }, wire := o1, «public» := o2
      } w side3.x side3.y
  ok { side3 with x := v, y := v1 }

/-- [seed_engine::check::slots::add_across]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.add_across_loop.body
  {T : Type} (BigInst : check.Big T) (a : program.Wire) (store1 : store.Store)
  (w : Slice T) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (check.Side T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (check.Side
    T))) (Slice (check.Side T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ← Slice.index_usize out s
    let t ← Slice.index_usize w 0#usize
    let d ← store.Store.point store1 a
    let s2 ← BigInst.WholeInst.of d
    let t1 ← Slice.index_usize s2 s
    let t2 ← BigInst.WholeInst.times t t1
    let t3 ← BigInst.WholeInst.minus s1.z t2
    let (s3, index_mut_back) ← Slice.index_mut_usize out s
    let s4 := index_mut_back { s3 with z := t3 }
    ok (cont (iter1, s4))

/-- [seed_engine::check::slots::add_across]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.add_across_loop
  {T : Type} (BigInst : check.Big T) (a : program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (check.Side T))
  (store1 : store.Store) (w : Slice T) :
  Result (Slice (check.Side T))
  := do
  loop
    (fun (iter1, out1) => check.slots.add_across_loop.body BigInst a store1 w
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::add_across]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.add_across
  {T : Type} (BigInst : check.Big T) (out : Slice (check.Side T))
  (store1 : store.Store) (line : program.Line) (w : Slice T) :
  Result (Slice (check.Side T))
  := do
  match line.form.linear with
  | none => ok out
  | some a =>
    match line.slot with
    | none =>
      let i := Slice.len out
      check.slots.add_across_loop BigInst a { start := 1#usize, «end» := i }
        out store1 w
    | some _ => ok out

/-- [seed_engine::check::slots::add_parts]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.add_parts_loop.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (store1 : store.Store) (r : program.Ring) (i : Std.Usize)
  (v : alloc.vec.Vec program.Wire) (w : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (check.Side T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (check.Side
    T))) (Slice (check.Side T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let part ← program.Form.impl.linear w1
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w2
    let part1 ← program.Line.plain (r, i) part (none, none) none 0#u64
    let s ← Slice.index_usize out n.slot
    let t ← BigInst.rows plan store1 part1 w false
    let t1 ← BigInst.WholeInst.minus s.z t
    let (s1, index_mut_back) ← Slice.index_mut_usize out n.slot
    let s2 := index_mut_back { s1 with z := t1 }
    ok (cont (iter1, s2))

/-- [seed_engine::check::slots::add_parts]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.add_parts_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (check.Side T)) (plan : program.Plan) (store1 : store.Store)
  (r : program.Ring) (i : Std.Usize) (v : alloc.vec.Vec program.Wire)
  (w : Slice T) :
  Result (Slice (check.Side T))
  := do
  loop
    (fun (iter1, out1) => check.slots.add_parts_loop.body BigInst plan store1 r
      i v w iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::add_parts]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.add_parts
  {T : Type} (BigInst : check.Big T) (out : Slice (check.Side T))
  (plan : program.Plan) (store1 : store.Store) (line : program.Line)
  (w : Slice T) :
  Result (Slice (check.Side T))
  := do
  let i := alloc.vec.Vec.len line.parts
  check.slots.add_parts_loop BigInst { start := 0#usize, «end» := i } out plan
    store1 line.ring line.count line.parts w

/-- [seed_engine::check::slots::add_groups]: loop body 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.add_groups_loop0_loop0.body
  {T : Type} (w : Slice T) (left : program.Wire) (right : program.Wire)
  (iter : core.ops.range.Range Std.Usize) (groups : check.Groups T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Groups T))
    (check.Groups T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done groups)
  | some group =>
    let i := alloc.vec.Vec.len groups.weights
    let v ←
      alloc.vec.Vec.push groups.entries ({ left, right, group, weight := i } :
        check.Entry)
    let t ← Slice.index_usize w group
    let v1 ← alloc.vec.Vec.push groups.weights t
    ok (cont (iter1, { groups with entries := v, weights := v1 }))

/-- [seed_engine::check::slots::add_groups]: loop 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.add_groups_loop0_loop0
  {T : Type} (iter : core.ops.range.Range Std.Usize) (groups : check.Groups T)
  (w : Slice T) (left : program.Wire) (right : program.Wire) :
  Result (check.Groups T)
  := do
  loop
    (fun (iter1, groups1) => check.slots.add_groups_loop0_loop0.body w left
      right iter1 groups1)
    (iter, groups)

/-- [seed_engine::check::slots::add_groups]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.add_groups_loop0.body
  {T : Type} (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Slice T)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (groups : check.Groups T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Groups T))
    (check.Groups T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done groups)
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let groups1 ←
      check.slots.add_groups_loop0_loop0 { start := 0#usize, «end» := count }
        groups w left right
    let i := alloc.vec.Vec.len groups1.entries
    let i1 ← core.num.Usize.div_ceil i 8#usize
    ok (cont (iter1, { groups1 with size := i1 }))

/-- [seed_engine::check::slots::add_groups]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.add_groups_loop0
  {T : Type} (iter : core.ops.range.Range Std.Usize) (groups : check.Groups T)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Slice T)
  (count : Std.Usize) :
  Result (check.Groups T)
  := do
  loop
    (fun (iter1, groups1) => check.slots.add_groups_loop0.body v w count iter1
      groups1)
    (iter, groups)

/-- [seed_engine::check::slots::add_groups]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.add_groups
  {T : Type} (BigInst : check.Big T) (groups : check.Groups T)
  (line : program.Line) (w : Slice T) (count : Std.Usize) :
  Result (check.Groups T)
  := do
  let i := alloc.vec.Vec.len line.form.products
  check.slots.add_groups_loop0 { start := 0#usize, «end» := i } groups
    line.form.products w count

/-- [seed_engine::check::slots::in_rows]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.in_rows
  (line : program.Line) (folded : Bool) (stars : Bool) : Result Bool := do
  if folded
  then ok false
  else
    let b : Bool ←
      if stars
      then
        let b1 := core.option.Option.is_some line.form.star
        if b1
        then alloc.vec.Vec.is_empty Global line.form.products
        else ok false
      else ok false
    ok (¬ b)

/-- [seed_engine::check::slots::own_small]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.own_small
  {T : Type} (BigInst : check.Big T) (side : check.Side T)
  (p : (program.Plan × store.Store)) (line : program.Line) (w : Slice T)
  (p1 : (Bool × Bool)) :
  Result (check.Side T)
  := do
  let (plan, store1) := p
  let (folded, stars) := p1
  let b := core.option.Option.is_none line.dot
  let side1 ←
    if b
    then
      do
      let b1 ← check.slots.in_rows line folded stars
      let t ← BigInst.rows plan store1 line w b1
      let t1 ← BigInst.WholeInst.minus side.z t
      ok { side with z := t1 }
    else ok side
  let side2 ←
    if folded || stars
    then
      do
      let (v, v1) ← BigInst.starred plan store1 line w side1.x side1.y
      ok { side1 with x := v, y := v1 }
    else ok side1
  if folded
  then
    let i ← BigInst.PACK
    let i1 ← core.num.Usize.div_ceil line.count i
    let g ← check.slots.add_groups BigInst side2.groups line w i1
    ok { side2 with groups := g }
  else
    let g ← check.slots.add_groups BigInst side2.groups line w 0#usize
    ok { side2 with groups := g }

/-- [seed_engine::check::slots::empty]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.empty_loop.body
  {T : Type} (BigInst : check.Big T) (room : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (check.Side T))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (check.Side T))) (alloc.vec.Vec (check.Side T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← Slice.index_usize room s
    let x := alloc.vec.Vec.with_capacity T i
    let i1 ← Slice.index_usize room s
    let y := alloc.vec.Vec.with_capacity T i1
    let z ←
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let out1 ←
      alloc.vec.Vec.push out
        ({
           groups :=
             {
               entries := (alloc.vec.Vec.new check.Entry),
               weights := (alloc.vec.Vec.new T),
               size := 0#usize
             },
           first := (alloc.vec.Vec.new T),
           x,
           y,
           z,
           others := (alloc.vec.Vec.new T)
         } : check.Side T)
    ok (cont (iter1, out1))

/-- [seed_engine::check::slots::empty]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.empty_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (room : Slice Std.Usize) (out : alloc.vec.Vec (check.Side T)) :
  Result (alloc.vec.Vec (check.Side T))
  := do
  loop
    (fun (iter1, out1) => check.slots.empty_loop.body BigInst room iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::empty]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.empty
  {T : Type} (BigInst : check.Big T) (room : Slice Std.Usize) :
  Result (alloc.vec.Vec (check.Side T))
  := do
  let i := Slice.len room
  let out := alloc.vec.Vec.with_capacity (check.Side T) i
  let i1 := Slice.len room
  check.slots.empty_loop BigInst { start := 0#usize, «end» := i1 } room out

/-- [seed_engine::check::slots::room]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.room_loop0.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (stars : Bool)
  (room : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.Usize)) (program.Plan × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, room))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ← program.Line.joined line
    let i3 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        room i3
    let i5 ← i4 + i2
    match line.form.star with
    | none => let room1 := index_mut_back i5
              ok (cont (iter1, stars, room1))
    | some p =>
      if stars
      then
        let (_, s) := p
        let i6 ← program.Plan.count plan s
        let room1 := index_mut_back i5
        let i7 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
        let (i8, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) room1 i7
        let i9 ← i8 + i6
        let room2 := index_mut_back1 i9
        ok (cont (iter1, true, room2))
      else let room1 := index_mut_back i5
           ok (cont (iter1, false, room1))

/-- [seed_engine::check::slots::room]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.room_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (stars : Bool) (room : alloc.vec.Vec Std.Usize)
  :
  Result (program.Plan × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, stars1, room1) => check.slots.room_loop0.body plan v iter1
      stars1 room1)
    (iter, stars, room)

/-- [seed_engine::check::slots::room]: loop body 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.room_loop1.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 := alloc.vec.Vec.len line.form.products
    let i3 ← line.count * i2
    let i4 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        room i4
    let i6 ← i5 + i3
    let room1 := index_mut_back i6
    ok (cont (iter1, room1))

/-- [seed_engine::check::slots::room]: loop 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.room_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (room : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, room1) => check.slots.room_loop1.body plan v iter1 room1)
    (iter, room)

/-- [seed_engine::check::slots::room]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.room
  (plan : program.Plan) (test : program.firm.Test) (slots : Std.Usize)
  (stars : Bool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let room ← alloc.vec.from_elem core.clone.CloneUsize 1#usize slots
  let i := alloc.vec.Vec.len test.small
  let (plan1, room1) ←
    check.slots.room_loop0 { start := 0#usize, «end» := i } plan test.small
      stars room
  let i1 := alloc.vec.Vec.len test.whole
  check.slots.room_loop1 { start := 0#usize, «end» := i1 } plan1 test.whole
    room1

/-- [seed_engine::check::slots::split]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.split_loop0.body
  {T : Type} (BigInst : check.Big T) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (v11 : alloc.vec.Vec Std.Usize) (store1 : store.Store) (stars : Bool)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (folded : Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (check.Side T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (check.Side T))) (alloc.vec.Vec (check.Side T)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some i6 =>
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v11
        i6
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v3 i7
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i6
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        weights { start := i8 }
    let i9 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (check.Side T)) out i9
    let s1 ←
      check.slots.own_small BigInst s
        ({
           terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
           parties := p,
           nodes := v,
           steps := v1,
           publics := v2,
           lines := v3,
           regions := v4,
           ties := v5,
           numbers := v6,
           factors := v7,
           factors_ready := i3,
           own_wires := i4,
           link := o,
           weighed := i5,
           folds := v8,
           run := b,
           checks := v9,
           covered := b1,
           rounds := v10,
           firm := o1,
           seals := o2
         }, store1) line w (folded, stars)
    let out1 := index_mut_back s1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
    let s3 ←
      check.slots.add_parts BigInst s2
        {
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i3,
          own_wires := i4,
          link := o,
          weighed := i5,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } store1 line w
    let out2 := deref_mut_back s3
    ok (cont (iter1, out2))

/-- [seed_engine::check::slots::split]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.split_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (v11 : alloc.vec.Vec Std.Usize) (store1 : store.Store) (stars : Bool)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (folded : Bool) (out : alloc.vec.Vec (check.Side T)) :
  Result (alloc.vec.Vec (check.Side T))
  := do
  loop
    (fun (iter1, out1) => check.slots.split_loop0.body BigInst i i1 a l i2 p v
      v1 v2 v3 v4 v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 v11 store1 stars
      weights starts folded iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::split]: loop body 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.split_loop1.body
  {T : Type} (BigInst : check.Big T) (v : alloc.vec.Vec program.Line)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (store1 : store.Store) (weights : alloc.vec.Vec T)
  (starts : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (check.Side T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (check.Side T))) (alloc.vec.Vec (check.Side T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v i1
    let i2 := alloc.vec.Vec.len v1
    let i3 ← i2 + i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i3
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        weights { start := i4 }
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← check.slots.add_across BigInst s store1 line w
    let out1 := deref_mut_back s1
    let i5 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (check.Side T)) out1 i5
    let s3 ← check.slots.own_whole BigInst s2 store1 line w
    let out2 := index_mut_back s3
    ok (cont (iter1, out2))

/-- [seed_engine::check::slots::split]: loop 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.split_loop1
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.Line) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (check.Side T)) :
  Result (alloc.vec.Vec (check.Side T))
  := do
  loop
    (fun (iter1, out1) => check.slots.split_loop1.body BigInst v v1 v2 store1
      weights starts iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::split]: loop body 2:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.split_loop2.body
  {T : Type} (BigInst : check.Big T) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (v11 : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (check.Side T))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (check.Side T))) (alloc.vec.Vec (check.Side T)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some i6 =>
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v11
        i6
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v3 i7
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i6
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        weights { start := i8 }
    let i9 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (check.Side T)) out i9
    let s1 ←
      check.slots.add_dot BigInst s
        {
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i3,
          own_wires := i4,
          link := o,
          weighed := i5,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } store1 line w
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::check::slots::split]: loop 2:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.split_loop2
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (v11 : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (check.Side T)) :
  Result (alloc.vec.Vec (check.Side T))
  := do
  loop
    (fun (iter1, out1) => check.slots.split_loop2.body BigInst i i1 a l i2 p v
      v1 v2 v3 v4 v5 v6 v7 i3 i4 o i5 v8 b v9 b1 v10 o1 o2 v11 store1 weights
      starts iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::split]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.split
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (test : program.firm.Test) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) (stars : Bool) :
  Result ((alloc.vec.Vec (check.Side T)) × mldsa.keccak.Stream)
  := do
  let (p, coins1) ← check.slots.weights BigInst plan test coins without
  let b ← alloc.vec.Vec.is_empty Global test.blocks
  let (weights, starts) := p
  let v ← check.slots.room plan test plan.terms.slots ((¬ b) || stars)
  let s := alloc.vec.Vec.deref v
  let out ← check.slots.empty BigInst s
  let i := alloc.vec.Vec.len test.small
  let out1 ←
    check.slots.split_loop0 BigInst { start := 0#usize, «end» := i }
      plan.terms.n plan.terms.f plan.terms.holders plan.terms.long
      plan.terms.slots plan.parties plan.nodes plan.steps plan.publics
      plan.lines plan.regions plan.ties plan.numbers plan.factors
      plan.factors_ready plan.own_wires plan.link plan.weighed plan.folds
      plan.run plan.checks plan.covered plan.rounds plan.firm plan.seals
      test.small store1 stars weights starts (¬ b) out
  let i1 := alloc.vec.Vec.len test.whole
  let out2 ←
    check.slots.split_loop1 BigInst { start := 0#usize, «end» := i1 }
      plan.lines test.small test.whole store1 weights starts out1
  let i2 := alloc.vec.Vec.len test.small
  let out3 ←
    check.slots.split_loop2 BigInst { start := 0#usize, «end» := i2 }
      plan.terms.n plan.terms.f plan.terms.holders plan.terms.long
      plan.terms.slots plan.parties plan.nodes plan.steps plan.publics
      plan.lines plan.regions plan.ties plan.numbers plan.factors
      plan.factors_ready plan.own_wires plan.link plan.weighed plan.folds
      plan.run plan.checks plan.covered plan.rounds plan.firm plan.seals
      test.small store1 weights starts out2
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out3)
  let s2 ← check.slots.add_lasts BigInst s1 test store1 without
  let out4 := deref_mut_back s2
  ok (out4, coins1)

/-- [seed_engine::check::slots::sides]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.sides
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (test : program.firm.Test) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result ((alloc.vec.Vec (check.Side T)) × mldsa.keccak.Stream)
  := do
  check.slots.split BigInst plan test store1 coins without false

/-- [seed_engine::check::slots::values]: loop body 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.values_loop0_loop0.body
  {T : Type} (WeighedInst : check.slots.Weighed T) («over» : T)
  (part : alloc.vec.Vec T) (w : T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) out m
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) part m
    let t2 ← WeighedInst.BigInst.WholeInst.times w «over»
    let t3 ← WeighedInst.BigInst.WholeInst.times t1 t2
    let t4 ← WeighedInst.BigInst.WholeInst.plus t t3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) out m
    let out1 := index_mut_back t4
    ok (cont (iter1, out1))

/-- [seed_engine::check::slots::values]: loop 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.values_loop0_loop0
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (iter : core.ops.range.Range Std.Usize) («over» : T) (out : alloc.vec.Vec T)
  (part : alloc.vec.Vec T) (w : T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => check.slots.values_loop0_loop0.body WeighedInst «over»
      part w iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::values]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.values_loop0.body
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (sides : Slice (check.Side T)) (plan : program.Plan) (store1 : store.Store)
  (b : Std.Usize) (me : Std.Usize) («over» : T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ← Slice.index_usize sides s
    let b1 ← alloc.vec.Vec.is_empty Global s1.x
    if b1
    then ok (cont (iter1, out))
    else
      let s2 ← Slice.index_usize sides s
      let part ← check.Side.values WeighedInst.BigInst s2 plan store1 b
      let w ← WeighedInst.weight plan.terms plan.parties.wide me s
      let i := alloc.vec.Vec.len out
      let out1 ←
        check.slots.values_loop0_loop0 WeighedInst
          { start := 0#usize, «end» := i } «over» out part w
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          WeighedInst.BigInst.WholeInst.zeroizeDefaultIsZeroesInst) part
      ok (cont (iter1, out1))

/-- [seed_engine::check::slots::values]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.values_loop0
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (iter : core.ops.range.Range Std.Usize) (sides : Slice (check.Side T))
  (plan : program.Plan) (store1 : store.Store) (b : Std.Usize) (me : Std.Usize)
  («over» : T) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => check.slots.values_loop0.body WeighedInst sides plan
      store1 b me «over» iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::values]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.values
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (sides : Slice (check.Side T)) (plan : program.Plan) (store1 : store.Store)
  (b : Std.Usize) (me : Std.Usize) («over» : T) :
  Result (alloc.vec.Vec T)
  := do
  let t ←
    WeighedInst.BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← 2#usize * b
  let i1 ← i - 2#usize
  let out ←
    alloc.vec.from_elem
      WeighedInst.BigInst.WholeInst.coremarkerCopyInst.cloneInst t i1
  let i2 := Slice.len sides
  check.slots.values_loop0 WeighedInst { start := 0#usize, «end» := i2 } sides
    plan store1 b me «over» out

/-- [seed_engine::check::slots::fold_one]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.fold_one
  {T : Type} (BigInst : check.Big T) (side : check.Side T)
  (plan : program.Plan) (store1 : store.Store) (wait : Bool) (kept : Slice T)
  (coin : T) :
  Result (check.Side T)
  := do
  let b ← alloc.vec.Vec.is_empty Global side.x
  if b
  then
    let t ←
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let v ← alloc.vec.Vec.push side.x t
    let t1 ←
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let v1 ← alloc.vec.Vec.push side.y t1
    let (_, side1) ←
      check.Side.fold BigInst { side with x := v, y := v1 } plan store1 false
        kept coin
    let v2 ← alloc.vec.Vec.clear Global side1.x
    let v3 ← alloc.vec.Vec.clear Global side1.y
    ok { side1 with x := v2, y := v3 }
  else
    let b1 ← alloc.vec.Vec.is_empty Global side.groups.entries
    let (_, side1) ←
      check.Side.fold BigInst side plan store1 (wait && (¬ b1)) kept coin
    ok side1

/-- [seed_engine::check::slots::fold]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.fold_loop.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (store1 : store.Store) (wait : Bool) (kept : Slice T) (coin : T)
  (none1 : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (sides : Slice (check.Side T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (check.Side
    T))) (Slice (check.Side T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sides)
  | some s =>
    let kept1 ←
      if s = 0#usize
      then ok kept
      else
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) none1
          ()
    let (s1, index_mut_back) ← Slice.index_mut_usize sides s
    let s2 ← check.slots.fold_one BigInst s1 plan store1 wait kept1 coin
    let s3 := index_mut_back s2
    ok (cont (iter1, s3))

/-- [seed_engine::check::slots::fold]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.fold_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (sides : Slice (check.Side T)) (plan : program.Plan) (store1 : store.Store)
  (wait : Bool) (kept : Slice T) (coin : T) (none1 : alloc.vec.Vec T) :
  Result (Slice (check.Side T))
  := do
  loop
    (fun (iter1, sides1) => check.slots.fold_loop.body BigInst plan store1 wait
      kept coin none1 iter1 sides1)
    (iter, sides)

/-- [seed_engine::check::slots::fold]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.fold
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (plan : program.Plan) (store1 : store.Store) (wait : Bool) (kept : Slice T)
  (coin : T) :
  Result (Bool × (Slice (check.Side T)))
  := do
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := Slice.len kept
  let none1 ←
    alloc.vec.from_elem BigInst.WholeInst.coremarkerCopyInst.cloneInst t i
  let b ← BigInst.WholeInst.is_node coin
  if b
  then ok (false, sides)
  else
    let i1 := Slice.len sides
    let sides1 ←
      check.slots.fold_loop BigInst { start := 0#usize, «end» := i1 } sides
        plan store1 wait kept coin none1
    ok (true, sides1)

/-- [seed_engine::check::slots::tested]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.tested_loop0.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (v : alloc.vec.Vec program.firm.Last) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some s =>
    let b ← alloc.vec.Vec.is_empty Global v
    let all ←
      if b
      then
        do
        let s1 ← Slice.index_usize sides s
        let s2 := alloc.vec.Vec.deref s1.x
        let s3 ← Slice.index_usize sides s
        let s4 := alloc.vec.Vec.deref s3.y
        BigInst.WholeInst.dot s2 s4
      else
        BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s1 ← Slice.index_usize sides s
    let t ← BigInst.WholeInst.minus all s1.z
    let rows1 ← alloc.vec.Vec.push rows t
    ok (cont (iter1, rows1))

/-- [seed_engine::check::slots::tested]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.tested_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (sides : Slice (check.Side T)) (v : alloc.vec.Vec program.firm.Last)
  (rows : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, rows1) => check.slots.tested_loop0.body BigInst sides v iter1
      rows1)
    (iter, rows)

/-- [seed_engine::check::slots::tested]: loop body 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.tested_loop1.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (plan : program.Plan) (v : alloc.vec.Vec program.firm.Last)
  (store1 : store.Store) (iter : core.ops.range.Range Std.Usize)
  (lasts : alloc.vec.Vec T) (rows : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) ((alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lasts, rows))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let i1 := l1.place
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps i1
    match step.public with
    | none => ok (cont (iter1, lasts, rows))
    | some «public» =>
      let d ← store.Store.public store1 «public»
      let s ← BigInst.WholeInst.of d
      let x ← Slice.index_usize s 0#usize
      let s1 ← Slice.index_usize sides l.slot
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          s1.x 0#usize
      let t1 ← BigInst.WholeInst.minus t x
      let lasts1 ← alloc.vec.Vec.push lasts t1
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) rows
          l.slot
      let s2 ← Slice.index_usize sides l.slot
      let t3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          s2.y 0#usize
      let t4 ← BigInst.WholeInst.times x t3
      let t5 ← BigInst.WholeInst.plus t2 t4
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) rows
          l.slot
      let rows1 := index_mut_back t5
      ok (cont (iter1, lasts1, rows1))

/-- [seed_engine::check::slots::tested]: loop 1:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.tested_loop1
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (sides : Slice (check.Side T)) (plan : program.Plan)
  (v : alloc.vec.Vec program.firm.Last) (store1 : store.Store)
  (lasts : alloc.vec.Vec T) (rows : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, lasts1, rows1) => check.slots.tested_loop1.body BigInst sides
      plan v store1 iter1 lasts1 rows1)
    (iter, lasts, rows)

/-- [seed_engine::check::slots::tested]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.tested
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (plan : program.Plan) (test : program.firm.Test) (store1 : store.Store) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  let i := alloc.vec.Vec.len test.lasts
  let lasts := alloc.vec.Vec.with_capacity T i
  let i1 := Slice.len sides
  let rows := alloc.vec.Vec.with_capacity T i1
  let i2 := Slice.len sides
  let rows1 ←
    check.slots.tested_loop0 BigInst { start := 0#usize, «end» := i2 } sides
      test.lasts rows
  let i3 := alloc.vec.Vec.len test.lasts
  check.slots.tested_loop1 BigInst { start := 0#usize, «end» := i3 } sides plan
    test.lasts store1 lasts rows1

/-- [seed_engine::check::slots::blinded]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.blinded_loop.body
  {T : Type} (WeighedInst : check.slots.Weighed T) (plan : program.Plan)
  (store1 : store.Store) (me : Std.Usize)
  (blinds : Slice (Option program.Wire)) (parts : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let o1 ← Slice.index_usize blinds s
    let i := Slice.len parts
    match o1 with
    | none => ok (cont (iter1, out))
    | some b =>
      if s < i
      then
        let w ← WeighedInst.weight plan.terms plan.parties.preparers me s
        let d ← store.Store.point store1 b
        let s1 ← WeighedInst.BigInst.WholeInst.of d
        let t ← Slice.index_usize s1 0#usize
        let t1 ← Slice.index_usize parts s
        let t2 ← WeighedInst.BigInst.WholeInst.times t t1
        let t3 ← WeighedInst.BigInst.WholeInst.times w t2
        let out1 ← WeighedInst.BigInst.WholeInst.plus out t3
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [seed_engine::check::slots::blinded]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.blinded_loop
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (me : Std.Usize)
  (blinds : Slice (Option program.Wire)) (parts : Slice T) (out : T) :
  Result T
  := do
  loop
    (fun (iter1, out1) => check.slots.blinded_loop.body WeighedInst plan store1
      me blinds parts iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::blinded]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.blinded
  {T : Type} (WeighedInst : check.slots.Weighed T) (plan : program.Plan)
  (store1 : store.Store) (me : Std.Usize)
  (blinds : Slice (Option program.Wire)) (parts : Slice T) :
  Result T
  := do
  let out ←
    WeighedInst.BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := Slice.len blinds
  check.slots.blinded_loop WeighedInst { start := 0#usize, «end» := i } plan
    store1 me blinds parts out

/-- [seed_engine::check::slots::terms]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.terms_loop.body
  {T : Type} (WeighedInst : check.slots.Weighed T) (plan : program.Plan)
  (v : alloc.vec.Vec program.firm.Last) (store1 : store.Store) (me : Std.Usize)
  (lasts : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (program.Plan × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, out))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let w ← WeighedInst.weight plan.terms plan.parties.preparers me l.slot
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let d ← store.Store.point store1 l1.blind
    let s ← WeighedInst.BigInst.WholeInst.of d
    let t ← Slice.index_usize s 0#usize
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) lasts i
    let t2 ← WeighedInst.BigInst.WholeInst.times t t1
    let t3 ← WeighedInst.BigInst.WholeInst.times w t2
    let out1 ← alloc.vec.Vec.push out t3
    ok (cont (iter1, out1))

/-- [seed_engine::check::slots::terms]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.terms_loop
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec program.firm.Last) (store1 : store.Store) (me : Std.Usize)
  (lasts : alloc.vec.Vec T) (out : alloc.vec.Vec T) :
  Result (program.Plan × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, out1) => check.slots.terms_loop.body WeighedInst plan v store1
      me lasts iter1 out1)
    (iter, out)

/-- [seed_engine::check::slots::terms]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.terms
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (sides : Slice (check.Side T)) (plan : program.Plan)
  (test : program.firm.Test) (store1 : store.Store) (me : Std.Usize)
  (gap : store.Data) :
  Result (alloc.vec.Vec T)
  := do
  let p ← check.slots.tested WeighedInst.BigInst sides plan test store1
  let i := alloc.vec.Vec.len test.lasts
  let i1 ← i + 2#usize
  let out := alloc.vec.Vec.with_capacity T i1
  let (lasts, rows) := p
  let i2 := alloc.vec.Vec.len lasts
  let (plan1, out1) ←
    check.slots.terms_loop WeighedInst { start := 0#usize, «end» := i2 } plan
      test.lasts store1 me lasts out
  let b ← alloc.vec.Vec.is_empty Global test.rows
  let out2 ←
    if b
    then ok out1
    else
      do
      let s := alloc.vec.Vec.deref test.rows
      let s1 := alloc.vec.Vec.deref rows
      let t ← check.slots.blinded WeighedInst plan1 store1 me s s1
      alloc.vec.Vec.push out1 t
  let b1 ← alloc.vec.Vec.is_empty Global test.gap
  let out3 ←
    if b1
    then ok out2
    else
      do
      let s := alloc.vec.Vec.deref test.gap
      let s1 ← WeighedInst.BigInst.WholeInst.of gap
      let t ← check.slots.blinded WeighedInst plan1 store1 me s s1
      alloc.vec.Vec.push out2 t
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      WeighedInst.BigInst.WholeInst.zeroizeDefaultIsZeroesInst) lasts
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      WeighedInst.BigInst.WholeInst.zeroizeDefaultIsZeroesInst) rows
  ok out3

/-- [seed_engine::check::slots::total]: loop body 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots.total_loop.body
  {T : Type} (WeighedInst : check.slots.Weighed T) (terms1 : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize terms1 i
    let out1 ← WeighedInst.BigInst.WholeInst.plus out t
    ok (cont (iter1, out1))

/-- [seed_engine::check::slots::total]: loop 0:
    Source: 'seed-engine/src/check/slots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots.total_loop
  {T : Type} (WeighedInst : check.slots.Weighed T)
  (iter : core.ops.range.Range Std.Usize) (terms1 : Slice T) (out : T) :
  Result T
  := do
  loop
    (fun (iter1, out1) => check.slots.total_loop.body WeighedInst terms1 iter1
      out1)
    (iter, out)

/-- [seed_engine::check::slots::total]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.total
  {T : Type} (WeighedInst : check.slots.Weighed T) (plan : program.Plan)
  (me : Std.Usize) (terms1 : Slice T) (word : store.Data) :
  Result store.Data
  := do
  let t ← WeighedInst.weight plan.terms plan.parties.preparers me 0#usize
  let s ← WeighedInst.BigInst.WholeInst.of word
  let t1 ← Slice.index_usize s 0#usize
  let out ← WeighedInst.BigInst.WholeInst.times t t1
  let i := Slice.len terms1
  let out1 ←
    check.slots.total_loop WeighedInst { start := 0#usize, «end» := i } terms1
      out
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ out1 ] : Array T 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  WeighedInst.BigInst.WholeInst.wrap ret

/-- [seed_engine::check::slots::sum]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.sum
  (plan : program.Plan) (me : Std.Usize) (terms1 : store.Data)
  (word : store.Data) :
  Result store.Data
  := do
  match word with
  | store.Data.None =>
    let s ← store.Data.p terms1
    check.slots.total fp.P.Insts.Seed_engineCheckSlotsWeighed plan me s
      store.Data.None
  | store.Data.Words _ =>
    let s ← store.Data.p terms1
    check.slots.total fp.P.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.Residues _ =>
    let s ← store.Data.p terms1
    check.slots.total fp.P.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.K _ =>
    let s ← store.Data.k terms1
    check.slots.total k.K.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.F _ =>
    let s ← store.Data.f terms1
    check.slots.total fq.F.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.Wide _ =>
    let s ← store.Data.p terms1
    check.slots.total fp.P.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.L _ =>
    let s ← store.Data.l terms1
    check.slots.total lam.Lam.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.Six _ =>
    let s ← store.Data.p terms1
    check.slots.total fp.P.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.P _ =>
    let s ← store.Data.p terms1
    check.slots.total fp.P.Insts.Seed_engineCheckSlotsWeighed plan me s word
  | store.Data.Large _ =>
    let s ← store.Data.p terms1
    check.slots.total fp.P.Insts.Seed_engineCheckSlotsWeighed plan me s word

/-- [seed_engine::check::slots::{seed_engine::check::slots::Spread}::new]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.Spread.new
  (plan : program.Plan) (test : program.firm.Test) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result (check.slots.Spread × mldsa.keccak.Stream)
  := do
  match test.ring with
  | program.Ring.Bit =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.Residue =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.K =>
    let (v, coins1) ←
      check.slots.sides k.K.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.K v, coins1)
  | program.Ring.F =>
    let (v, coins1) ←
      check.slots.sides fq.F.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.F v, coins1)
  | program.Ring.Z _ =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.L _ =>
    let (v, coins1) ←
      check.slots.sides lam.Lam.Insts.Seed_engineCheckBig plan test store1
        coins without
    ok (check.slots.Sides.L v, coins1)
  | program.Ring.P =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.Six =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.Short =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.P26 =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.Large =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)
  | program.Ring.Large6 =>
    let (v, coins1) ←
      check.slots.sides fp.P.Insts.Seed_engineCheckBig plan test store1 coins
        without
    ok (check.slots.Sides.P v, coins1)

/-- [seed_engine::check::slots::{seed_engine::check::slots::Spread}::values]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.Spread.values
  (self : check.slots.Spread) (plan : program.Plan) (test : program.firm.Test)
  (store1 : store.Store) (level : Std.Usize) (me : Std.Usize) :
  Result store.Data
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      test.blocks level
  match self with
  | check.slots.Sides.K s =>
    let s1 := alloc.vec.Vec.deref s
    let k1 ←
      k.K.Insts.Seed_engineCheckSlotsWeighed.weight plan.terms
        plan.parties.wide me 0#usize
    let k2 ← k.K.inverse k1
    let v ←
      check.slots.values k.K.Insts.Seed_engineCheckSlotsWeighed s1 plan store1
        b me k2
    k.K.Insts.Seed_engineCheckWhole.wrap v
  | check.slots.Sides.F s =>
    let s1 := alloc.vec.Vec.deref s
    let i ← fq.lagrange plan.parties.wide me
    let i1 ← fq.inverse i
    let f ← fq.F.embed i1
    let v ←
      check.slots.values fq.F.Insts.Seed_engineCheckSlotsWeighed s1 plan store1
        b me f
    fq.F.Insts.Seed_engineCheckWhole.wrap v
  | check.slots.Sides.P s =>
    let s1 := alloc.vec.Vec.deref s
    let i ← fp.lagrange_at plan.parties.wide me 0#usize
    let i1 ← fp.inverse i
    let p ← fp.P.embed i1
    let v ←
      check.slots.values fp.P.Insts.Seed_engineCheckSlotsWeighed s1 plan store1
        b me p
    fp.P.Insts.Seed_engineCheckWhole.wrap v
  | check.slots.Sides.L s =>
    let e ← keys.Terms.small plan.terms
    let a ← gr.lagrange e plan.parties.wide me 0#u8
    let «over» ← gr.inverse e a
    let s1 := alloc.vec.Vec.deref s
    let v ← lam.Lam.basis e
    let s2 := alloc.vec.Vec.deref v
    let l ← lam.Lam.embed s2 «over» 32#usize
    let v1 ←
      check.slots.values lam.Lam.Insts.Seed_engineCheckSlotsWeighed s1 plan
        store1 b me l
    ok (store.Data.L v1)

/-- [seed_engine::check::slots::{seed_engine::check::slots::Spread}::fold]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.Spread.fold
  (self : check.slots.Spread) (plan : program.Plan) (test : program.firm.Test)
  (store1 : store.Store) (level : Std.Usize) (coins : mldsa.keccak.Stream) :
  Result (Bool × check.slots.Spread × mldsa.keccak.Stream)
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Place)
      test.levels level
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps p
  match s.out with
  | none => ok (false, self, coins)
  | some kept =>
    let wait ← if test.split
               then ok (level = 0#usize)
               else ok false
    let shown ← store.Store.point store1 kept
    match self with
    | check.slots.Sides.K s1 =>
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s1)
      let s3 ← store.Data.k shown
      let (k1, coins1) ← k.K.draw coins
      let (b, s4) ←
        check.slots.fold k.K.Insts.Seed_engineCheckBig s2 plan store1 wait s3
          k1
      let s5 := deref_mut_back s4
      ok (b, check.slots.Sides.K s5, coins1)
    | check.slots.Sides.F s1 =>
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s1)
      let s3 ← store.Data.f shown
      let (f, coins1) ← fq.F.draw coins
      let (b, s4) ←
        check.slots.fold fq.F.Insts.Seed_engineCheckBig s2 plan store1 wait s3
          f
      let s5 := deref_mut_back s4
      ok (b, check.slots.Sides.F s5, coins1)
    | check.slots.Sides.P s1 =>
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s1)
      let s3 ← store.Data.p shown
      let (p1, coins1) ← fp.P.draw coins
      let (b, s4) ←
        check.slots.fold fp.P.Insts.Seed_engineCheckBig s2 plan store1 wait s3
          p1
      let s5 := deref_mut_back s4
      ok (b, check.slots.Sides.P s5, coins1)
    | check.slots.Sides.L s1 =>
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s1)
      let s3 ← store.Data.l shown
      let (l, coins1) ← lam.Lam.draw coins 22#usize
      let (b, s4) ←
        check.slots.fold lam.Lam.Insts.Seed_engineCheckBig s2 plan store1 wait
          s3 l
      let s5 := deref_mut_back s4
      ok (b, check.slots.Sides.L s5, coins1)

/-- [seed_engine::check::slots::{seed_engine::check::slots::Spread}::left]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.Spread.left
  (self : check.slots.Spread) (slot : Std.Usize) : Result store.Data := do
  match self with
  | check.slots.Sides.K s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (check.Side
        k.K)) s slot
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) 
        s1.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    k.K.Insts.Seed_engineCheckWhole.wrap ret
  | check.slots.Sides.F s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (check.Side
        fq.F)) s slot
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) 
        s1.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array fq.F 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    fq.F.Insts.Seed_engineCheckWhole.wrap ret
  | check.slots.Sides.P s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (check.Side
        fp.P)) s slot
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) 
        s1.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    fp.P.Insts.Seed_engineCheckWhole.wrap ret
  | check.slots.Sides.L s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (check.Side
        lam.Lam)) s slot
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) 
        s1.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ l ] : Array lam.Lam
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.L ret)

/-- [seed_engine::check::slots::{seed_engine::check::slots::Spread}::terms]:
    Source: 'seed-engine/src/check/slots.rs' -/
def _root_.seed_engine.check.slots.Spread.terms
  (self : check.slots.Spread) (plan : program.Plan) (test : program.firm.Test)
  (store1 : store.Store) (me : Std.Usize) (gap : store.Data) :
  Result store.Data
  := do
  match self with
  | check.slots.Sides.K s =>
    let s1 := alloc.vec.Vec.deref s
    let v ←
      check.slots.terms k.K.Insts.Seed_engineCheckSlotsWeighed s1 plan test
        store1 me gap
    k.K.Insts.Seed_engineCheckWhole.wrap v
  | check.slots.Sides.F s =>
    let s1 := alloc.vec.Vec.deref s
    let v ←
      check.slots.terms fq.F.Insts.Seed_engineCheckSlotsWeighed s1 plan test
        store1 me gap
    fq.F.Insts.Seed_engineCheckWhole.wrap v
  | check.slots.Sides.P s =>
    let s1 := alloc.vec.Vec.deref s
    let v ←
      check.slots.terms fp.P.Insts.Seed_engineCheckSlotsWeighed s1 plan test
        store1 me gap
    fp.P.Insts.Seed_engineCheckWhole.wrap v
  | check.slots.Sides.L s =>
    let s1 := alloc.vec.Vec.deref s
    let v ←
      check.slots.terms lam.Lam.Insts.Seed_engineCheckSlotsWeighed s1 plan test
        store1 me gap
    ok (store.Data.L v)

end seed_engine
