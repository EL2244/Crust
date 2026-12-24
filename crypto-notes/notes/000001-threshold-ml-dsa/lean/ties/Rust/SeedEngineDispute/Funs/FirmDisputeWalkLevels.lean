-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeRows
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.SeedEngineDispute.Funs.FirmDisputeWalk
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::walk::levels::less_if]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.less_if
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : T) (y : T)
  (wanted : Bool) :
  Result T
  := do
  if wanted
  then fieldWholeInst.checkBigInst.WholeInst.minus x y
  else ok x

/-- [seed_engine::firm::dispute::walk::levels::level]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.level_loop0.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (far : Slice T)
  (b : Std.Usize) (replies : Slice T) (c : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (z : Slice T) (claim : T) (kept : T)
  (terms1 : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T) × T × T ×
    T) ((Slice T) × T × T × T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, claim, kept, terms1))
  | some m =>
    let i ← 2#usize * m
    let v ← Slice.index_usize c i
    let t ← Slice.index_usize replies m
    let wire1 ← fieldWholeInst.checkBigInst.WholeInst.plus v.whole t
    let i1 ← 2#usize * m
    let i2 ← i1 + 1#usize
    let v1 ← Slice.index_usize c i2
    let t1 ← Slice.index_usize z 0#usize
    let i3 ← m + 1#usize
    let t2 ← firm.dispute.walk.levels.less_if fieldWholeInst t1 wire1 (i3 < b)
    let s ← Slice.update z 0#usize t2
    let i4 ← m + 1#usize
    let claim1 ←
      firm.dispute.walk.levels.less_if fieldWholeInst claim v1.whole (i4 < b)
    let i5 ← m + 1#usize
    let t3 ← Slice.index_usize far i5
    let t4 ← fieldWholeInst.checkBigInst.WholeInst.times t3 wire1
    let kept1 ← fieldWholeInst.checkBigInst.WholeInst.plus kept t4
    let i6 ← m + 1#usize
    let t5 ← Slice.index_usize far i6
    let t6 ← fieldWholeInst.checkBigInst.WholeInst.times t5 v1.whole
    let terms2 ← fieldWholeInst.checkBigInst.WholeInst.plus terms1 t6
    ok (cont (iter1, s, claim1, kept1, terms2))

/-- [seed_engine::firm::dispute::walk::levels::level]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.level_loop0
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (far : Slice T) (b : Std.Usize)
  (replies : Slice T) (c : Slice (firm.dispute.sums.Value T)) (z : Slice T)
  (claim : T) (kept : T) (terms1 : T) :
  Result ((Slice T) × T × T × T)
  := do
  loop
    (fun (iter1, z1, claim1, kept1, terms2) =>
      firm.dispute.walk.levels.level_loop0.body fieldWholeInst far b replies c
      iter1 z1 claim1 kept1 terms2)
    (iter, z, claim, kept, terms1)

/-- [seed_engine::firm::dispute::walk::levels::level]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.level_loop1.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (far : Slice T)
  (iter : core.ops.range.Range Std.Usize) (z : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some s =>
    let t ← Slice.index_usize z s
    let t1 ← Slice.index_usize far 0#usize
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t t1
    let s1 ← Slice.update z s t2
    ok (cont (iter1, s1))

/-- [seed_engine::firm::dispute::walk::levels::level]: loop 1:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.level_loop1
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (far : Slice T) (z : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, z1) => firm.dispute.walk.levels.level_loop1.body
      fieldWholeInst far iter1 z1)
    (iter, z)

/-- [seed_engine::firm::dispute::walk::levels::level]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.level
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (far : Slice T)
  (b : Std.Usize) (replies : Slice T) (c : Slice (firm.dispute.sums.Value T))
  (z : Slice T) (claim : T) :
  Result (T × (Slice T))
  := do
  let kept ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let terms1 ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← 2#usize * b
  let i1 ← i - 2#usize
  let (z1, claim1, kept1, terms2) ←
    firm.dispute.walk.levels.level_loop0 fieldWholeInst
      { start := 0#usize, «end» := i1 } far b replies c z claim kept terms1
  let i2 := Slice.len z1
  let z2 ←
    firm.dispute.walk.levels.level_loop1 fieldWholeInst
      { start := 0#usize, «end» := i2 } far z1
  let t ← Slice.index_usize z2 0#usize
  let t1 ← fieldWholeInst.checkBigInst.WholeInst.plus t kept1
  let z3 ← Slice.update z2 0#usize t1
  let t2 ← Slice.index_usize far 0#usize
  let t3 ← fieldWholeInst.checkBigInst.WholeInst.times claim1 t2
  let t4 ← fieldWholeInst.checkBigInst.WholeInst.plus t3 terms2
  ok (t4, z3)

/-- [seed_engine::firm::dispute::walk::levels::wholes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.wholes_loop.body
  {T : Type} (c : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize c i
    let out1 ← alloc.vec.Vec.push out v.whole
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::levels::wholes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.wholes_loop
  {T : Type} (iter : core.ops.range.Range Std.Usize)
  (c : Slice (firm.dispute.sums.Value T)) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.levels.wholes_loop.body c iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::levels::wholes]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.wholes
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (c : Slice (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len c
  firm.dispute.walk.levels.wholes_loop { start := 0#usize, «end» := i } c
    (alloc.vec.Vec.new T)

/-- [seed_engine::firm::dispute::walk::levels::nodes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.nodes_loop.body
  (plan : program.Plan) (v : alloc.vec.Vec program.Place)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some l =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Place)
        v l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps p
    let i ← 2#usize * s.count
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [seed_engine::firm::dispute::walk::levels::nodes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.nodes_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec program.Place) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => firm.dispute.walk.levels.nodes_loop.body plan v
      iter1 count1)
    (iter, count)

/-- [seed_engine::firm::dispute::walk::levels::nodes]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.nodes
  (plan : program.Plan) (test : program.firm.Test) : Result Std.Usize := do
  let i := alloc.vec.Vec.len test.levels
  firm.dispute.walk.levels.nodes_loop { start := 0#usize, «end» := i } plan
    test.levels 0#usize

/-- [seed_engine::firm::dispute::walk::levels::less_products]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.less_products_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (lasts : Slice program.firm.Last) (factors : Slice T) (j : Std.Usize)
  (y : Slice (firm.dispute.sums.Value T)) (left : Slice (alloc.vec.Vec T))
  (iter : core.ops.range.Range Std.Usize) (claim : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done claim)
  | some i =>
    let l ← Slice.index_usize lasts i
    let t ← Slice.index_usize factors l.slot
    let v ← Slice.index_usize left i
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v j
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t t1
    let v1 ← Slice.index_usize y i
    let t3 ← fieldWholeInst.checkBigInst.WholeInst.times t2 v1.whole
    let claim1 ← fieldWholeInst.checkBigInst.WholeInst.minus claim t3
    ok (cont (iter1, claim1))

/-- [seed_engine::firm::dispute::walk::levels::less_products]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.less_products_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (lasts : Slice program.firm.Last)
  (factors : Slice T) (j : Std.Usize) (y : Slice (firm.dispute.sums.Value T))
  (claim : T) (left : Slice (alloc.vec.Vec T)) :
  Result T
  := do
  loop
    (fun (iter1, claim1) => firm.dispute.walk.levels.less_products_loop.body
      fieldWholeInst lasts factors j y left iter1 claim1)
    (iter, claim)

/-- [seed_engine::firm::dispute::walk::levels::less_products]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.less_products
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (lasts : Slice program.firm.Last) (factors : Slice T)
  (p : ((Slice (alloc.vec.Vec T)) × Std.Usize))
  (y : Slice (firm.dispute.sums.Value T)) (claim : T) :
  Result T
  := do
  let (left, j) := p
  let i := Slice.len lasts
  firm.dispute.walk.levels.less_products_loop fieldWholeInst
    { start := 0#usize, «end» := i } lasts factors j y claim left

/-- [seed_engine::firm::dispute::walk::levels::less_opened]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.less_opened_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (store1 : store.Store)
  (lasts : Slice program.firm.Last) (y : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (z : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let l ← Slice.index_usize lasts i
    let t ← Slice.index_usize z l.slot
    let l1 ← Slice.index_usize lasts i
    let t1 ← firm.dispute.walk.opened fieldWholeInst plan store1 l1
    let v ← Slice.index_usize y i
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t1 v.whole
    let t3 ← fieldWholeInst.checkBigInst.WholeInst.minus t t2
    let s ← Slice.update z l.slot t3
    ok (cont (iter1, s))

/-- [seed_engine::firm::dispute::walk::levels::less_opened]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.less_opened_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (lasts : Slice program.firm.Last)
  (y : Slice (firm.dispute.sums.Value T)) (z : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, z1) => firm.dispute.walk.levels.less_opened_loop.body
      fieldWholeInst plan store1 lasts y iter1 z1)
    (iter, z)

/-- [seed_engine::firm::dispute::walk::levels::less_opened]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.less_opened
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (store1 : store.Store)
  (lasts : Slice program.firm.Last) (y : Slice (firm.dispute.sums.Value T))
  (z : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len lasts
  firm.dispute.walk.levels.less_opened_loop fieldWholeInst
    { start := 0#usize, «end» := i } plan store1 lasts y z

/-- [seed_engine::firm::dispute::walk::levels::cancel]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.cancel_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (z : Slice T) (parts : Slice (alloc.vec.Vec T))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some s =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        program.Wire)) test.rows s
    let b := core.option.Option.is_none o1
    let b1 : Bool ←
      if b
      then ok true
      else
        do
        let t ← Slice.index_usize z s
        let v ← Slice.index_usize parts s
        let t1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v j
        let t2 ← fieldWholeInst.checkBigInst.WholeInst.plus t t1
        fieldWholeInst.is_zero t2
    ok (cont (iter1, good && b1))

/-- [seed_engine::firm::dispute::walk::levels::cancel]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.cancel_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (test : program.firm.Test)
  (z : Slice T) (parts : Slice (alloc.vec.Vec T)) (j : Std.Usize) (good : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.dispute.walk.levels.cancel_loop.body
      fieldWholeInst test z parts j iter1 good1)
    (iter, good)

/-- [seed_engine::firm::dispute::walk::levels::cancel]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.cancel
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (z : Slice T) (parts : Slice (alloc.vec.Vec T))
  (j : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len z
  firm.dispute.walk.levels.cancel_loop fieldWholeInst
    { start := 0#usize, «end» := i } test z parts j true

/-- [seed_engine::firm::dispute::walk::levels::side]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.side
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (test : program.firm.Test) (left : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (k1 : Std.Usize)
  :
  Result ((Array Std.Usize 3#usize) × (alloc.vec.Vec T))
  := do
  let first := alloc.vec.Vec.len test.lasts
  if k1 < first
  then
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) test.lasts k1
    let v ← Slice.index_usize left k1
    let v1 ←
      alloc.vec.CloneVec.clone
        fieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst v
    ok (Array.make 3#usize [ firm.dispute.asks.LEFT, l.slot, 0#usize ], v1)
  else
    let i ← 2#usize * first
    if k1 < i
    then
      let i1 ← k1 - first
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.firm.Last) test.lasts i1
      let i2 ← k1 - first
      let v ← firm.dispute.walk.column fieldWholeInst claims i2
      ok (Array.make 3#usize [ firm.dispute.asks.RIGHT, l.slot, 0#usize ], v)
    else
      let i1 ← 2#usize * first
      let i2 ← k1 - i1
      let i3 ← k1 - first
      let v ← firm.dispute.walk.column fieldWholeInst claims i3
      ok (Array.make 3#usize [ firm.dispute.asks.Z, i2, 0#usize ], v)

/-- [seed_engine::firm::dispute::walk::levels::{impl core::clone::Clone for seed_engine::firm::dispute::walk::levels::Node}::clone]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Node.Insts.CoreCloneClone.clone
  (self : firm.dispute.walk.levels.Node) :
  Result firm.dispute.walk.levels.Node
  := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::walk::levels::{impl core::clone::Clone for seed_engine::firm::dispute::walk::levels::Node}]
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.levels.Node.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.walk.levels.Node := {
  clone := firm.dispute.walk.levels.Node.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::walk::levels::{impl core::marker::Copy for seed_engine::firm::dispute::walk::levels::Node}]
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.levels.Node.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.walk.levels.Node := {
  cloneInst := firm.dispute.walk.levels.Node.Insts.CoreCloneClone
}

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::fold]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.fold_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (p : program.Plan) (s : store.Store)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec program.Place)
  (c : Slice (firm.dispute.sums.Value T))
  (iter : core.ops.range.Range Std.Usize) (z : Slice T) (claim : T)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T) × T ×
    Std.Usize) (T × (Slice T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claim, z))
  | some l =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Place)
        v1 l
    let replies ← firm.dispute.walk.reply fieldWholeInst p s p1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        T)) self.public.far l
    let s1 := alloc.vec.Vec.deref v2
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice
        (firm.dispute.sums.Value T)) c { start := «at» }
    let (claim1, z1) ←
      firm.dispute.walk.levels.level fieldWholeInst s1 b replies s2 z claim
    let i ← 4#usize * b
    let i1 ← i - 4#usize
    let at1 ← «at» + i1
    ok (cont (iter1, z1, claim1, at1))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::fold]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.fold_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (p : program.Plan) (s : store.Store) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec program.Place) (c : Slice (firm.dispute.sums.Value T))
  (z : Slice T) (claim : T) («at» : Std.Usize) :
  Result (T × (Slice T))
  := do
  loop
    (fun (iter1, z1, claim1, at1) =>
      firm.dispute.walk.levels.Walk.fold_loop.body fieldWholeInst self p s v v1
      c iter1 z1 claim1 at1)
    (iter, z, claim, «at»)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::fold]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.fold
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (test : program.firm.Test) (c : Slice (firm.dispute.sums.Value T))
  (z : Slice T) (claim : T) :
  Result (T × (Slice T))
  := do
  let i := alloc.vec.Vec.len test.levels
  firm.dispute.walk.levels.Walk.fold_loop fieldWholeInst
    { start := 0#usize, «end» := i } self v.plan v.store test.blocks
    test.levels c z claim 0#usize

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::keeps]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.keeps
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (t : (program.firm.Test × (Slice (alloc.vec.Vec T)) × (Slice (alloc.vec.Vec
  T)))) (j : Std.Usize) (c : Slice (firm.dispute.sums.Value T)) :
  Result Bool
  := do
  let (test, left, parts) := t
  let first := alloc.vec.Vec.len test.lasts
  let i ← first + v.plan.terms.slots
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      (firm.dispute.sums.Value T)) c { start := first, «end» := i }
  let z ← firm.dispute.walk.levels.wholes fieldWholeInst s
  let i1 ← first + v.plan.terms.slots
  let v1 ← Slice.index_usize c i1
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      T)) self.factors j
  let s1 := alloc.vec.Vec.deref v2
  let s2 := alloc.vec.Vec.deref z
  let t1 ← fieldWholeInst.checkBigInst.WholeInst.dot s1 s2
  let claim ← fieldWholeInst.checkBigInst.WholeInst.plus v1.whole t1
  let i2 ← first + v.plan.terms.slots
  let i3 ← i2 + 1#usize
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (firm.dispute.sums.Value
      T)) c { start := i3 }
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
  let (claim1, s5) ←
    firm.dispute.walk.levels.Walk.fold fieldWholeInst self v test s3 s4 claim
  let s6 := alloc.vec.Vec.deref test.lasts
  let v3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      T)) self.factors j
  let s7 := alloc.vec.Vec.deref v3
  let claim2 ←
    firm.dispute.walk.levels.less_products fieldWholeInst s6 s7 (left, j) c
      claim1
  let s8 := alloc.vec.Vec.deref test.lasts
  let z1 := deref_mut_back s5
  let (s9, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z1)
  let s10 ←
    firm.dispute.walk.levels.less_opened fieldWholeInst v.plan v.store s8 c s9
  let b ← fieldWholeInst.is_zero claim2
  let i4 ← firm.rule.ONE_PANEL
  let b1 ← rule.off v.without i4
  let z2 := deref_mut_back1 s10
  let s11 := alloc.vec.Vec.deref z2
  let b2 ← firm.dispute.walk.levels.cancel fieldWholeInst test s11 parts j
  ok ((b || b1) && b2)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_levels]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_levels_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (t : program.firm.Test) (s2 : Slice (alloc.vec.Vec T))
  (s3 : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v ← Slice.index_usize claims j
    let s4 := alloc.vec.Vec.deref v
    let b ←
      firm.dispute.walk.levels.Walk.keeps fieldWholeInst self
        { plan := p, store := s, rid := a, views := s1, without := i } (t, s2,
        s3) j s4
    let i1 ← lift (UScalar.cast_fromBool .U32 (¬ b))
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.all j
    let i3 ← i1 <<< i2
    let bad1 ← lift (bad ||| i3)
    ok (cont (iter1, bad1))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_levels]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_levels_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64) (t : program.firm.Test)
  (s2 : Slice (alloc.vec.Vec T)) (s3 : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (bad : Std.U32)
  :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => firm.dispute.walk.levels.Walk.false_levels_loop.body
      fieldWholeInst self p s a s1 i t s2 s3 claims iter1 bad1)
    (iter, bad)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_levels]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_levels
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (earlier : (program.firm.Test × (Slice (alloc.vec.Vec T)) × (Slice
  (alloc.vec.Vec T))))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result Std.U32
  := do
  let (t, s, s1) := earlier
  let i := Slice.len claims
  firm.dispute.walk.levels.Walk.false_levels_loop fieldWholeInst
    { start := 0#usize, «end» := i } self v.plan v.store v.rid v.views
    v.without t s s1 claims 0#u32

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_side]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.unfit_side_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (test : program.firm.Test)
  (left : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k1 =>
    let (_, v) ←
      firm.dispute.walk.levels.side fieldWholeInst test left claims k1
    let s := alloc.vec.Vec.deref v
    let b ← firm.dispute.field.Curve.fits fieldWholeInst self.curve s
    if b
    then ok (cont iter1)
    else ok (done o)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_side]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.unfit_side_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (test : program.firm.Test) (left : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.levels.Walk.unfit_side_loop.body
      fieldWholeInst self test left claims iter1)
    iter

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::unfit_side]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.unfit_side
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (test : program.firm.Test)
  (left : Slice (alloc.vec.Vec T))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (count : Std.Usize) :
  Result (Option Std.Usize)
  := do
  firm.dispute.walk.levels.Walk.unfit_side_loop fieldWholeInst
    { start := 0#usize, «end» := count } self test left claims

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_open]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_open_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (p : program.Plan) (s : store.Store)
  (lasts : Slice program.firm.Last) (left : Slice (alloc.vec.Vec T))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let v ← Slice.index_usize left i
    let s1 := alloc.vec.Vec.deref v
    let l ← Slice.index_usize lasts i
    let t ← firm.dispute.field.Curve.value fieldWholeInst self.curve s1 l.slot
    let l1 ← Slice.index_usize lasts i
    let t1 ← firm.dispute.walk.opened fieldWholeInst p s l1
    let b ← fieldWholeInst.same t t1
    if b
    then ok (cont iter1)
    else ok (done o)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_open]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_open_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (p : program.Plan) (s : store.Store) (lasts : Slice program.firm.Last)
  (left : Slice (alloc.vec.Vec T)) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.walk.levels.Walk.false_open_loop.body
      fieldWholeInst self p s lasts left iter1)
    iter

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_open]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_open
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (lasts : Slice program.firm.Last) (left : Slice (alloc.vec.Vec T)) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len lasts
  firm.dispute.walk.levels.Walk.false_open_loop fieldWholeInst
    { start := 0#usize, «end» := i } self v.plan v.store lasts left

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::open_terms]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.open_terms_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec Std.Usize) (terms1 : keys.Terms) (panel : Std.U32)
  (slot : Std.Usize) (x : Slice T) (base : firm.dispute.field.Base)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Value T))) (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let a ← firm.dispute.field.Base.slot base terms1 slot
    let weight ← firm.dispute.field.Base.weight base panel i a
    let t ← fieldWholeInst.small base weight
    let t1 ← Slice.index_usize x j
    let t2 ← fieldWholeInst.checkBigInst.WholeInst.times t t1
    let v1 ← firm.dispute.sums.Value.impl.whole fieldWholeInst t2
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::open_terms]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.open_terms_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (terms1 : keys.Terms) (panel : Std.U32) (slot : Std.Usize) (x : Slice T)
  (base : firm.dispute.field.Base)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.levels.Walk.open_terms_loop.body
      fieldWholeInst v terms1 panel slot x base iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::open_terms]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.open_terms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (terms1 : keys.Terms) (panel : Std.U32)
  (slot : Std.Usize) (x : Slice T) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of terms1 r
  let i := alloc.vec.Vec.len self.all
  firm.dispute.walk.levels.Walk.open_terms_loop fieldWholeInst
    { start := 0#usize, «end» := i } self.all terms1 panel slot x base
    (alloc.vec.Vec.new (firm.dispute.sums.Value T))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_in]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_in_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (place : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (first : Std.Usize) (replies : Slice T) (mask : Option program.Wire)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option
    firm.dispute.walk.levels.Node))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some m =>
    let i ← 2#usize * m
    let «at» ← first + i
    let masks ← firm.dispute.walk.column fieldWholeInst claims «at»
    let s := alloc.vec.Vec.deref masks
    let b ← firm.dispute.field.Curve.fits fieldWholeInst self.curve s
    let b1 := core.option.Option.is_some mask
    if (¬ b) && b1
    then ok (done (some { place, m, «at», mask }))
    else
      let i1 ← «at» + 1#usize
      let v ← firm.dispute.walk.column fieldWholeInst claims i1
      let s1 := alloc.vec.Vec.deref v
      let t ← firm.dispute.walk.total fieldWholeInst s1
      let s2 := alloc.vec.Vec.deref masks
      let t1 ←
        firm.dispute.field.Curve.value fieldWholeInst self.curve s2 0#usize
      let t2 ← Slice.index_usize replies m
      let t3 ← fieldWholeInst.checkBigInst.WholeInst.plus t1 t2
      let b2 ← fieldWholeInst.same t t3
      if b2
      then ok (cont iter1)
      else ok (done (some { place, m, «at», mask := none }))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_in]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_in_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (place : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (first : Std.Usize) (replies : Slice T) (mask : Option program.Wire) :
  Result (Option firm.dispute.walk.levels.Node)
  := do
  loop
    (fun iter1 => firm.dispute.walk.levels.Walk.false_in_loop.body
      fieldWholeInst self place claims first replies mask iter1)
    iter

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_in]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_in
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (place : Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (first : Std.Usize) :
  Result (Option firm.dispute.walk.levels.Node)
  := do
  let replies ← firm.dispute.walk.reply fieldWholeInst v.plan v.store place
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      v.plan.steps place
  let i := Slice.len replies
  firm.dispute.walk.levels.Walk.false_in_loop fieldWholeInst
    { start := 0#usize, «end» := i } self place claims first replies 
    s.mask

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_node]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_node_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (p : program.Plan) (s : store.Store)
  (a : Array Std.U8 64#usize) (s1 : Slice (Array Std.U8 64#usize))
  (i : Std.U64) (v : alloc.vec.Vec program.Place)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) (Option
    firm.dispute.walk.levels.Node))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some l =>
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Place)
        v l
    let found ←
      firm.dispute.walk.levels.Walk.false_in fieldWholeInst self
        { plan := p, store := s, rid := a, views := s1, without := i } p1
        claims «at»
    let b := core.option.Option.is_some found
    if b
    then ok (done found)
    else
      let p2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Place) v l
      let s2 ← firm.dispute.walk.reply fieldWholeInst p s p2
      let i1 := Slice.len s2
      let i2 ← 2#usize * i1
      let at1 ← «at» + i2
      ok (cont (iter1, at1))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_node]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_node_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (p : program.Plan) (s : store.Store) (a : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U8 64#usize)) (i : Std.U64)
  (v : alloc.vec.Vec program.Place)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  («at» : Std.Usize) :
  Result (Option firm.dispute.walk.levels.Node)
  := do
  loop
    (fun (iter1, at1) => firm.dispute.walk.levels.Walk.false_node_loop.body
      fieldWholeInst self p s a s1 i v claims iter1 at1)
    (iter, «at»)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::false_node]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.false_node
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (test : program.firm.Test)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  («at» : Std.Usize) :
  Result (Option firm.dispute.walk.levels.Node)
  := do
  let i := alloc.vec.Vec.len test.levels
  firm.dispute.walk.levels.Walk.false_node_loop fieldWholeInst
    { start := 0#usize, «end» := i } self v.plan v.store v.rid v.views
    v.without test.levels claims «at»

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::node_terms]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.node_terms_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (firm.dispute.sums.Value T))) (alloc.vec.Vec (firm.dispute.sums.Value T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        T)) self.factors j
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v 0#usize
    let v1 ← Slice.index_usize claims j
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v1 «at»
    let mask ← fieldWholeInst.checkBigInst.WholeInst.times t v2.whole
    let v3 ← Slice.index_usize claims j
    let i ← «at» + 1#usize
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v3 i
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.minus v4.whole mask
    let v5 ← firm.dispute.sums.Value.impl.whole fieldWholeInst t1
    let out1 ← alloc.vec.Vec.push out v5
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::node_terms]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.levels.Walk.node_terms_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.walk.Walk T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  («at» : Std.Usize) (out : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.levels.Walk.node_terms_loop.body
      fieldWholeInst self claims «at» iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::node_terms]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.node_terms
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (firm.dispute.sums.Value T))
  := do
  let i := Slice.len claims
  firm.dispute.walk.levels.Walk.node_terms_loop fieldWholeInst
    { start := 0#usize, «end» := i } self claims «at» (alloc.vec.Vec.new
    (firm.dispute.sums.Value T))

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::after_levels]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.after_levels
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (p : (program.firm.Test × Std.Usize))
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  let (test, «at») := p
  let i ← «at» + 1#usize
  let o ←
    firm.dispute.walk.levels.Walk.false_node fieldWholeInst self v test claims
      i
  match o with
  | none =>
    let i1 ← firm.dispute.rows.Rows.len fieldWholeInst self.public.rows
    let v1 ← firm.dispute.walk.column fieldWholeInst claims «at»
    let (n, self1) ←
      firm.dispute.walk.Walk.rows fieldWholeInst self 0#usize i1 v1
    ok (n, self1, cache)
  | some node =>
    match node.mask with
    | none =>
      let v1 ←
        firm.dispute.walk.levels.Walk.node_terms fieldWholeInst self claims
          node.at
      let (n, self1) ←
        firm.dispute.walk.Walk.pads fieldWholeInst self v.plan node.place
          node.m v1
      ok (n, self1, cache)
    | some mask =>
      firm.dispute.walk.Walk.descend fieldWholeInst OuterInst self v cache
        outer (firm.dispute.Read.Lane mask node.m) (claims, node.at)

/-- [seed_engine::firm::dispute::walk::levels::{seed_engine::firm::dispute::walk::Walk<T>}::levels]:
    Source: 'seed-engine/src/firm/dispute/walk/levels.rs' -/
def _root_.seed_engine.firm.dispute.walk.levels.Walk.levels
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (t : (program.firm.Test × (Slice (alloc.vec.Vec T)) × (Slice (alloc.vec.Vec
  T)))) (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result firm.dispute.Next firm.dispute.Next) ×
    (firm.dispute.walk.Walk T) × firm.dispute.sums.Cache)
  := do
  let (test, left, _) := t
  let first := alloc.vec.Vec.len test.lasts
  let i ← first + v.plan.terms.slots
  let i1 ← i + 1#usize
  let i2 ← firm.dispute.walk.levels.nodes v.plan test
  let i3 ← i1 + i2
  let whole ← alloc.vec.from_elem core.clone.CloneBool true i3
  let r ← fieldWholeInst.RING
  let b ← firm.dispute.field.Base.of v.plan.terms r
  let s := alloc.vec.Vec.deref whole
  let r1 ← firm.dispute.walk.Walk.read fieldWholeInst self b answers s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let i4 ←
      firm.dispute.walk.levels.Walk.false_levels fieldWholeInst self v t s1
    let r2 ← firm.dispute.walk.named i4
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref val
      let i5 ← 2#usize * first
      let i6 ← i5 + v.plan.terms.slots
      let o ←
        firm.dispute.walk.levels.Walk.unfit_side fieldWholeInst self test left
          s2 i6
      match o with
      | none =>
        let s3 := alloc.vec.Vec.deref test.lasts
        let o1 ←
          firm.dispute.walk.levels.Walk.false_open fieldWholeInst self v s3
            left
        match o1 with
        | none =>
          let i7 ← first + v.plan.terms.slots
          let s4 := alloc.vec.Vec.deref val
          let (n, self1, cache1) ←
            firm.dispute.walk.levels.Walk.after_levels fieldWholeInst OuterInst
              self v cache outer (test, i7) s4
          ok (core.result.Result.Ok n, self1, cache1)
        | some i7 =>
          let l ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.firm.Last) test.lasts i7
          let place := l.place
          let s4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Step) v.plan.steps place
          let l1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.firm.Last) test.lasts i7
          let v1 ← Slice.index_usize left i7
          let s5 := alloc.vec.Vec.deref v1
          let terms1 ←
            firm.dispute.walk.levels.Walk.open_terms fieldWholeInst self
              v.plan.terms s4.senders l1.slot s5
          let (n, self1) ←
            firm.dispute.walk.Walk.pads fieldWholeInst self v.plan place
              0#usize terms1
          ok (core.result.Result.Ok n, self1, cache)
      | some k1 =>
        let s3 := alloc.vec.Vec.deref val
        let (of, points) ←
          firm.dispute.walk.levels.side fieldWholeInst test left s3 k1
        let s4 := alloc.vec.Vec.deref points
        let (n, self1, cache1) ←
          firm.dispute.walk.Walk.cut fieldWholeInst OuterInst self v cache
            outer of s4
        ok (core.result.Result.Ok n, self1, cache1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
      ok (r3, self, cache)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        firm.dispute.Next (core.convert.FromSame firm.dispute.Next) residual
    ok (r2, self, cache)

end seed_engine
