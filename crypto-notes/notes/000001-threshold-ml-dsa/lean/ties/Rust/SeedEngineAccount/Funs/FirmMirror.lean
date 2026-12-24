-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.FirmProbe
import Rust.Std.Extra.SortUnstable
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::mirror::reply]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.reply
  (p : program.Shown) (shadow : Bool) : Result store.Data := do
  if shadow
  then ok store.Data.None
  else
    if p.given
    then ok store.Data.None
    else firm.mirror.zeros p.ring p.count 1#usize

/-- [seed_engine::firm::mirror::replies]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.replies_loop.body
  (publics : Slice program.Shown) (shadow : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize publics i
    let d ← firm.mirror.reply s shadow
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::mirror::replies]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.replies_loop
  (iter : core.ops.range.Range Std.Usize) (publics : Slice program.Shown)
  (shadow : Bool) (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.mirror.replies_loop.body publics shadow iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::mirror::replies]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.replies
  (publics : Slice program.Shown) (shadow : Bool) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i := Slice.len publics
  firm.mirror.replies_loop { start := 0#usize, «end» := i } publics shadow
    (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::mirror::show_one]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.show_one
  (mask : Option program.Wire) (out : Option program.Wire) (i : Std.Usize)
  (shown : Slice (Option (Std.Usize × program.Wire))) :
  Result (Slice (Option (Std.Usize × program.Wire)))
  := do
  match mask with
  | none => ok shown
  | some mask1 =>
    match out with
    | none => ok shown
    | some out1 => Slice.update shown out1 (some (i, mask1))

/-- [seed_engine::firm::mirror::show]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.show_loop.body
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (shown : Slice (Option (Std.Usize × program.Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    (Std.Usize × program.Wire)))) (Slice (Option (Std.Usize × program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shown)
  | some k1 =>
    let (mask, out) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v k1
    let s ← Slice.update shown out (some (i, mask))
    ok (cont (iter1, s))

/-- [seed_engine::firm::mirror::show]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.show_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (i : Std.Usize)
  (shown : Slice (Option (Std.Usize × program.Wire))) :
  Result (Slice (Option (Std.Usize × program.Wire)))
  := do
  loop
    (fun (iter1, shown1) => firm.mirror.show_loop.body v i iter1 shown1)
    (iter, shown)

/-- [seed_engine::firm::mirror::show]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.show
  (step : program.Step) (i : Std.Usize)
  (shown : Slice (Option (Std.Usize × program.Wire))) :
  Result (Slice (Option (Std.Usize × program.Wire)))
  := do
  let shown1 ← firm.mirror.show_one step.mask step.out i shown
  let i1 := alloc.vec.Vec.len step.also
  firm.mirror.show_loop { start := 0#usize, «end» := i1 } step.also i shown1

/-- [seed_engine::firm::mirror::shown]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.shown_loop.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (Std.Usize × program.Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Std.Usize × program.Wire)))) (alloc.vec.Vec (Option (Std.Usize ×
    program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ← firm.mirror.show s i s1
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::mirror::shown]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.shown_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (out : alloc.vec.Vec (Option (Std.Usize × program.Wire))) :
  Result (alloc.vec.Vec (Option (Std.Usize × program.Wire)))
  := do
  loop
    (fun (iter1, out1) => firm.mirror.shown_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::firm::mirror::shown]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.shown
  (plan : program.Plan) :
  Result (alloc.vec.Vec (Option (Std.Usize × program.Wire)))
  := do
  let i := alloc.vec.Vec.len plan.nodes
  let out ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone (BuiltinClone
      (Std.Usize × program.Wire))) none i
  let i1 := alloc.vec.Vec.len plan.steps
  firm.mirror.shown_loop { start := 0#usize, «end» := i1 } plan.steps out

/-- [seed_engine::firm::mirror::linear]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.linear
  (op : program.Op) (lanes1 : Std.Usize) (count : Std.Usize) :
  Result program.Op
  := do
  match op with
  | program.Op.Drawn _ _ => ok op
  | program.Op.Second _ _ => ok op
  | program.Op.Low _ => ok op
  | program.Op.Sum parts _ => ok (program.Op.Sum parts false)
  | program.Op.Given => ok program.Op.Given
  | program.Op.OfSet _ => ok op
  | program.Op.Shown => ok program.Op.Shown
  | program.Op.Xor _ _ => ok op
  | program.Op.Not a =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (a, 0#usize, lanes1) ] :
        Array (program.Wire × Std.Usize × Std.Usize) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (program.Op.Concat ret)
  | program.Op.And a p => let i ← count + p
                          ok (program.Op.And a i)
  | program.Op.Flip a _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (a, 0#usize, lanes1) ] :
        Array (program.Wire × Std.Usize × Std.Usize) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (program.Op.Concat ret)
  | program.Op.Concat _ => ok op
  | program.Op.Pick _ _ => ok op
  | program.Op.Zero => ok program.Op.Zero

/-- [seed_engine::firm::mirror::bend]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.bend
  (node : program.Node) (shadow : Bool) (count : Std.Usize) :
  Result program.Node
  := do
  let node1 ←
    if shadow
    then ok node
    else
      do
      let o ← program.Op.Insts.CoreCloneClone.clone node.op
      let o1 ← firm.mirror.linear o node.count count
      ok { node with op := o1 }
  if shadow
  then ok { node1 with known := 0#u32 }
  else
    let (o, b) ←
      match node1.op with
      | program.Op.Drawn _ _ => ok (node1.op, false)
      | program.Op.Second _ _ => ok (node1.op, false)
      | program.Op.Low _ => ok (node1.op, false)
      | program.Op.Sum _ _ => ok (node1.op, false)
      | program.Op.Given => ok (program.Op.Given, false)
      | program.Op.OfSet _ => ok (node1.op, true)
      | program.Op.Shown => ok (program.Op.Shown, false)
      | program.Op.Xor _ _ => ok (node1.op, false)
      | program.Op.Not _ => ok (node1.op, false)
      | program.Op.And _ _ => ok (node1.op, false)
      | program.Op.Flip _ _ => ok (node1.op, false)
      | program.Op.Concat _ => ok (node1.op, false)
      | program.Op.Pick _ _ => ok (node1.op, false)
      | program.Op.Zero => ok (program.Op.Zero, false)
    if b
    then ok { node1 with op := o }
    else ok { node1 with known := 0#u32, op := o }

/-- [seed_engine::firm::mirror::bend_all]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.bend_all_loop.body
  (shadow : Bool) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice program.Node) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice program.Node))
    (Slice program.Node))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some i =>
    let (n, index_mut_back) ← Slice.index_mut_usize nodes i
    let n1 ← firm.mirror.bend n shadow count
    let s := index_mut_back n1
    ok (cont (iter1, s))

/-- [seed_engine::firm::mirror::bend_all]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.bend_all_loop
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice program.Node)
  (shadow : Bool) (count : Std.Usize) :
  Result (Slice program.Node)
  := do
  loop
    (fun (iter1, nodes1) => firm.mirror.bend_all_loop.body shadow count iter1
      nodes1)
    (iter, nodes)

/-- [seed_engine::firm::mirror::bend_all]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.bend_all
  (nodes : Slice program.Node) (shadow : Bool) (count : Std.Usize) :
  Result (Slice program.Node)
  := do
  let i := Slice.len nodes
  firm.mirror.bend_all_loop { start := 0#usize, «end» := i } nodes shadow count

/-- [seed_engine::firm::mirror::doubled]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.doubled_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (publics : alloc.vec.Vec program.Shown) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Shown)) (alloc.vec.Vec program.Shown))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done publics)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
        publics i
    let s1 ← program.Shown.Insts.CoreCloneClone.clone s
    let publics1 ← alloc.vec.Vec.push publics { s1 with given := true }
    ok (cont (iter1, publics1))

/-- [seed_engine::firm::mirror::doubled]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.doubled_loop
  (iter : core.ops.range.Range Std.Usize)
  (publics : alloc.vec.Vec program.Shown) :
  Result (alloc.vec.Vec program.Shown)
  := do
  loop
    (fun (iter1, publics1) => firm.mirror.doubled_loop.body iter1 publics1)
    (iter, publics)

/-- [seed_engine::firm::mirror::doubled]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[reducible]
def _root_.seed_engine.firm.mirror.doubled
  (publics : alloc.vec.Vec program.Shown) (count : Std.Usize) :
  Result (alloc.vec.Vec program.Shown)
  := do
  firm.mirror.doubled_loop { start := 0#usize, «end» := count } publics

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::new]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.new
  (plan : program.Plan) (shadow : Bool) : Result firm.mirror.Mirror := do
  let count := alloc.vec.Vec.len plan.publics
  if shadow
  then
    let v ← firm.mirror.doubled plan.publics 0#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut plan.nodes)
    let s1 ← firm.mirror.bend_all s true count
    let v1 := deref_mut_back s1
    let i := alloc.vec.Vec.len v1
    let v2 ← firm.probe.nothing i
    let i1 := alloc.vec.Vec.len v1
    let v3 ← firm.probe.nothing i1
    let s2 := alloc.vec.Vec.deref v
    let v4 ← firm.mirror.replies s2 true
    let i2 := alloc.vec.Vec.len plan.steps
    let v5 ← firm.probe.nothing i2
    let shown ← firm.mirror.shown { plan with nodes := v1, publics := v }
    ok
      {
        plan := { plan with nodes := v1, publics := v },
        store :=
          {
            points := v2,
            values := v3,
            publics := v4,
            handed := v5,
            stars :=
              (alloc.vec.Vec.new ((program.Wire × program.Wire) × store.Data))
          },
        shown,
        shadow := true,
        provers := 0#u32,
        words :=
          (alloc.vec.Vec.new
            ((alloc.vec.Vec
            Std.U8)
            ×
            Std.Usize
            ×
            (alloc.vec.Vec
            store.Data)))
      }
  else
    let v ← firm.mirror.doubled plan.publics count
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut plan.nodes)
    let s1 ← firm.mirror.bend_all s false count
    let v1 := deref_mut_back s1
    let i := alloc.vec.Vec.len v1
    let v2 ← firm.probe.nothing i
    let i1 := alloc.vec.Vec.len v1
    let v3 ← firm.probe.nothing i1
    let s2 := alloc.vec.Vec.deref v
    let v4 ← firm.mirror.replies s2 false
    let i2 := alloc.vec.Vec.len plan.steps
    let v5 ← firm.probe.nothing i2
    let shown ← firm.mirror.shown { plan with nodes := v1, publics := v }
    ok
      {
        plan := { plan with nodes := v1, publics := v },
        store :=
          {
            points := v2,
            values := v3,
            publics := v4,
            handed := v5,
            stars :=
              (alloc.vec.Vec.new ((program.Wire × program.Wire) × store.Data))
          },
        shown,
        shadow := false,
        provers := 0#u32,
        words :=
          (alloc.vec.Vec.new
            ((alloc.vec.Vec
            Std.U8)
            ×
            Std.Usize
            ×
            (alloc.vec.Vec
            store.Data)))
      }

/-- [seed_engine::firm::mirror::copy_all]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.copy_all_loop.body
  («from» : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (into : Slice store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data))
    (Slice store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let d ← Slice.index_usize «from» i
    let d1 ← firm.mirror.copy d
    let (d2, index_mut_back) ← Slice.index_mut_usize into i
    let into1 := index_mut_back d2
    let s ← Slice.update into1 i d1
    ok (cont (iter1, s))

/-- [seed_engine::firm::mirror::copy_all]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.copy_all_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice store.Data)
  («from» : Slice store.Data) :
  Result (Slice store.Data)
  := do
  loop
    (fun (iter1, into1) => firm.mirror.copy_all_loop.body «from» iter1 into1)
    (iter, into)

/-- [seed_engine::firm::mirror::copy_all]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[reducible]
def _root_.seed_engine.firm.mirror.copy_all
  (into : Slice store.Data) («from» : Slice store.Data) (count : Std.Usize) :
  Result (Slice store.Data)
  := do
  firm.mirror.copy_all_loop { start := 0#usize, «end» := count } into «from»

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::shadow]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.impl.shadow
  (plan : program.Plan) (publics : Slice store.Data) :
  Result firm.mirror.Mirror
  := do
  let out ← firm.mirror.Mirror.new plan true
  let room := alloc.vec.Vec.len out.store.publics
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.store.publics)
  let i := Slice.len publics
  if i < room
  then
    let room1 := Slice.len publics
    let s1 ← firm.mirror.copy_all s publics room1
    let v := deref_mut_back s1
    ok { out with store := { out.store with publics := v } }
  else
    let s1 ← firm.mirror.copy_all s publics room
    let v := deref_mut_back s1
    ok { out with store := { out.store with publics := v } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::of_run]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.of_run
  (run1 : run.Run) : Result firm.mirror.Mirror := do
  let p ← program.Plan.Insts.CoreCloneClone.clone run1.plan
  let s := alloc.vec.Vec.deref run1.store.publics
  firm.mirror.Mirror.impl.shadow p s

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::of_relay]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.of_relay
  (relay1 : relay.Relay) : Result firm.mirror.Mirror := do
  let p ← relay.Relay.impl.plan relay1
  let p1 ← program.Plan.Insts.CoreCloneClone.clone p
  let s ← relay.Relay.impl.publics relay1
  firm.mirror.Mirror.impl.shadow p1 s

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::draw]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.draw
  (self : firm.mirror.Mirror) (keys1 : Option keys.Keys)
  (names : Slice (Array Std.U8 64#usize)) (drawn : Slice program.Wire)
  (good : Bool) :
  Result ((Option Std.Usize) × firm.mirror.Mirror)
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch keys1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if good
    then
      let s ← firm.probe.wires val self.plan names drawn self.store
      ok (some val.me, { self with store := s })
    else ok (some val.me, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual
    ok (o, self)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::kind]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.kind
  (self : firm.mirror.Mirror) (i : Std.Usize) :
  Result (Bool × Bool × Bool)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  match n.op with
  | program.Op.Drawn _ _ => ok (true, true, false)
  | program.Op.Second _ _ => ok (false, false, true)
  | program.Op.Low _ => ok (false, false, false)
  | program.Op.Sum _ _ => ok (false, false, false)
  | program.Op.Given => ok (false, false, true)
  | program.Op.OfSet _ => ok (false, true, false)
  | program.Op.Shown => ok (false, false, true)
  | program.Op.Xor _ _ => ok (false, false, false)
  | program.Op.Not _ => ok (false, false, false)
  | program.Op.And _ _ => ok (false, false, false)
  | program.Op.Flip _ _ => ok (false, false, false)
  | program.Op.Concat _ => ok (false, false, false)
  | program.Op.Pick _ _ => ok (false, false, false)
  | program.Op.Zero => ok (false, false, false)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::unmask]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.unmask
  (self : firm.mirror.Mirror) (i : Std.Usize) (step : Std.Usize)
  (mask : program.Wire) :
  Result (Bool × firm.mirror.Mirror)
  := do
  let d ← store.Store.point self.store mask
  let points ← firm.mirror.copy d
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps step
  match s.public with
  | none =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) self.store.points i
    let v := index_mut_back points
    ok (true, { self with store := { self.store with points := v } })
  | some p =>
    if self.shadow
    then
      let d1 ← store.Store.public self.store p
      let b ← store.Data.is_some d1
      if b
      then
        let d2 ← store.Store.public self.store p
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.plan.nodes i
        let points1 ← terms.shift points d2 n.ring
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) self.store.points i
        let v := index_mut_back points1
        ok (true, { self with store := { self.store with points := v } })
      else ok (false, self)
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) self.store.points i
      let v := index_mut_back points
      ok (true, { self with store := { self.store with points := v } })

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::one]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.one
  (self : firm.mirror.Mirror) (i : Std.Usize) (me : Option Std.Usize) :
  Result (Bool × firm.mirror.Mirror)
  := do
  let e ← keys.Terms.small self.plan.terms
  let (drawn, basic, missing) ← firm.mirror.Mirror.kind self i
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (Std.Usize × program.Wire))) self.shown i
  match o with
  | none =>
    if self.shadow
    then
      if basic
      then
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.plan.nodes i
        let n1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.plan.nodes i
        let d ← firm.mirror.zeros n.ring n1.count e.m
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) self.store.points i
        let v := index_mut_back d
        ok (true, { self with store := { self.store with points := v } })
      else
        if missing
        then ok (false, self)
        else
          match me with
          | none =>
            let (b, s) ← terms.form self.plan self.store i e 0#usize
            ok (b, { self with store := s })
          | some me1 =>
            if drawn
            then
              let (b, s) ← terms.form self.plan self.store i e 0#usize
              ok (b, { self with store := s })
            else
              let (b, s) ← terms.form self.plan self.store i e me1
              ok (b, { self with store := s })
    else
      if missing
      then ok (false, self)
      else
        match me with
        | none => ok (true, self)
        | some me1 =>
          if drawn
          then ok (true, self)
          else
            let (b, s) ← terms.form self.plan self.store i e me1
            ok (b, { self with store := s })
  | some p => let (step, mask) := p
              firm.mirror.Mirror.unmask self i step mask

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::all]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.Mirror.all_loop.body
  (need : Slice Bool) (me : Option Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : firm.mirror.Mirror)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.mirror.Mirror ×
    Bool) (Bool × firm.mirror.Mirror))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, self))
  | some i =>
    let b ← Slice.index_usize need i
    if b
    then
      if good
      then
        let (good1, self1) ← firm.mirror.Mirror.one self i me
        ok (cont (iter1, self1, good1))
      else ok (cont (iter1, self, false))
    else ok (cont (iter1, self, good))

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::all]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.Mirror.all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.mirror.Mirror)
  (need : Slice Bool) (me : Option Std.Usize) (good : Bool) :
  Result (Bool × firm.mirror.Mirror)
  := do
  loop
    (fun (iter1, self1, good1) => firm.mirror.Mirror.all_loop.body need me
      iter1 self1 good1)
    (iter, self, good)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::all]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.all
  (self : firm.mirror.Mirror) (need : Slice Bool) (me : Option Std.Usize)
  (good : Bool) :
  Result (Bool × firm.mirror.Mirror)
  := do
  let i := Slice.len need
  firm.mirror.Mirror.all_loop { start := 0#usize, «end» := i } self need me
    good

/-- [seed_engine::firm::mirror::mark]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.mark_loop.body
  (wires : Slice program.Wire) (iter : core.ops.range.Range Std.Usize)
  (need : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done need)
  | some i =>
    let w ← Slice.index_usize wires i
    let s ← Slice.update need w true
    ok (cont (iter1, s))

/-- [seed_engine::firm::mirror::mark]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.mark_loop
  (iter : core.ops.range.Range Std.Usize) (need : Slice Bool)
  (wires : Slice program.Wire) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, need1) => firm.mirror.mark_loop.body wires iter1 need1)
    (iter, need)

/-- [seed_engine::firm::mirror::mark]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.mark
  (need : Slice Bool) (wires : Slice program.Wire) : Result (Slice Bool) := do
  let i := Slice.len wires
  firm.mirror.mark_loop { start := 0#usize, «end» := i } need wires

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::reads]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.reads
  (self : firm.mirror.Mirror) (i : Std.Usize) (names : Std.Usize)
  (needs : firm.mirror.Needs) :
  Result (Bool × firm.mirror.Needs)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut needs.need)
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let v ← terms.operands n.op
  let s1 := alloc.vec.Vec.deref v
  let s2 ← firm.mirror.mark s s1
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (Std.Usize × program.Wire))) self.shown i
  let v1 ←
    match o with
    | none => ok (deref_mut_back s2)
    | some p =>
      do
      let (_, mask) := p
      let v2 := deref_mut_back s2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v2
          mask
      ok (index_mut_back true)
  let o1 ← firm.probe.drawn_at self.plan i
  match o1 with
  | none => ok (true, { needs with need := v1 })
  | some p =>
    let (r, _) := p
    let v2 ← alloc.vec.Vec.push needs.drawn i
    if self.shadow
    then ok (true, { need := v1, drawn := v2 })
    else
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Region) self.plan.regions r
      let (i1, _) := r1.name
      ok (decide (i1 < names), { need := v1, drawn := v2 })

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::need]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.need
  (self : firm.mirror.Mirror) (i : Std.Usize) (names : Std.Usize)
  (needs : firm.mirror.Needs) :
  Result (Bool × firm.mirror.Needs)
  := do
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points i
  let b ← store.Data.is_some d
  let (b1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
      needs.need i
  let v := index_mut_back (b1 && (¬ b))
  let b2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i
  if b2
  then firm.mirror.Mirror.reads self i names { needs with need := v }
  else ok (true, { needs with need := v })

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::needs]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.Mirror.needs_loop.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (s : store.Store) (v11 : alloc.vec.Vec (Option (Std.Usize × program.Wire)))
  (b2 : Bool) (i3 : Std.U32)
  (v12 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (names : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (needs : firm.mirror.Needs)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.mirror.Needs ×
    Bool) (Bool × firm.mirror.Needs))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (good, needs))
  | some k1 =>
    let i4 ← count - 1#usize
    let i5 ← i4 - k1
    let (b3, needs1) ←
      firm.mirror.Mirror.need
        {
          plan :=
            {
              terms := t,
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i,
              own_wires := i1,
              link := o,
              weighed := i2,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          store := s,
          shown := v11,
          shadow := b2,
          provers := i3,
          words := v12
        } i5 names needs
    ok (cont (iter1, needs1, good && b3))

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::needs]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.Mirror.needs_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (s : store.Store) (v11 : alloc.vec.Vec (Option (Std.Usize × program.Wire)))
  (b2 : Bool) (i3 : Std.U32)
  (v12 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (names : Std.Usize) (needs : firm.mirror.Needs) (good : Bool)
  (count : Std.Usize) :
  Result (Bool × firm.mirror.Needs)
  := do
  loop
    (fun (iter1, needs1, good1) => firm.mirror.Mirror.needs_loop.body t p v v1
      v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 s v11 b2 i3 v12 names
      count iter1 needs1 good1)
    (iter, needs, good)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::needs]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.needs
  (self : firm.mirror.Mirror) (names : Std.Usize) (needs : firm.mirror.Needs)
  (good : Bool) :
  Result (Bool × firm.mirror.Needs)
  := do
  let count := alloc.vec.Vec.len self.plan.nodes
  firm.mirror.Mirror.needs_loop { start := 0#usize, «end» := count }
    self.plan.terms self.plan.parties self.plan.nodes self.plan.steps
    self.plan.publics self.plan.lines self.plan.regions self.plan.ties
    self.plan.numbers self.plan.factors self.plan.factors_ready
    self.plan.own_wires self.plan.link self.plan.weighed self.plan.folds
    self.plan.run self.plan.checks self.plan.covered self.plan.rounds
    self.plan.firm self.plan.seals self.store self.shown self.shadow
    self.provers self.words names needs good count

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::formed]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.formed
  (self : firm.mirror.Mirror) (keys1 : Option keys.Keys)
  (names : Slice (Array Std.U8 64#usize)) (wanted : Slice program.Wire) :
  Result (Bool × firm.mirror.Mirror)
  := do
  let i := alloc.vec.Vec.len self.plan.nodes
  let v ← alloc.vec.from_elem core.clone.CloneBool false i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← firm.mirror.mark s wanted
  let i1 := Slice.len names
  let v1 := deref_mut_back s1
  let b := core.option.Option.is_some keys1
  let (good, needs) ←
    firm.mirror.Mirror.needs self i1
      { need := v1, drawn := (alloc.vec.Vec.new program.Wire) } (b !=
      self.shadow)
  let s2 := alloc.vec.Vec.deref needs.drawn
  let (me, self1) ← firm.mirror.Mirror.draw self keys1 names s2 good
  let s3 := alloc.vec.Vec.deref needs.need
  firm.mirror.Mirror.all self1 s3 me good

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::form]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.form
  (self : firm.mirror.Mirror) (keys1 : Option keys.Keys)
  (names : Slice (Array Std.U8 64#usize)) (wanted : Slice program.Wire) :
  Result (Bool × firm.mirror.Mirror)
  := do
  firm.mirror.Mirror.formed self keys1 names wanted

/-- [seed_engine::firm::mirror::low_bits]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.low_bits_loop.body
  (x : Slice Std.U64) (count : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bits : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some k1 =>
    let i ← Slice.index_usize x k1
    let i1 ← lift (i &&& 1#u64)
    let i2 ← k1 % count
    let i3 ← i2 % 64#usize
    let i4 ← i1 <<< i3
    let i5 ← k1 / count
    let i6 ← i5 * each
    let i7 ← k1 % count
    let i8 ← i7 / 64#usize
    let i9 ← i6 + i8
    let (i10, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        bits i9
    let i11 ← lift (i10 ||| i4)
    let bits1 := index_mut_back i11
    ok (cont (iter1, bits1))

/-- [seed_engine::firm::mirror::low_bits]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.low_bits_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (count : Std.Usize) (each : Std.Usize) (bits : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, bits1) => firm.mirror.low_bits_loop.body x count each iter1
      bits1)
    (iter, bits)

/-- [seed_engine::firm::mirror::low_bits]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.low_bits
  (x : Slice Std.U64) (m : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let each ← core.num.Usize.div_ceil count 64#usize
  let i ← m * each
  let bits ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 ← m * count
  firm.mirror.low_bits_loop { start := 0#usize, «end» := i1 } x count each bits

/-- [seed_engine::firm::mirror::lowered]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.lowered
  (x : store.Data) (low : Bool) (m : Std.Usize) (count : Std.Usize) :
  Result store.Data
  := do
  if low
  then
    let s ← store.Data.wide x
    let v ← firm.mirror.low_bits s m count
    ok (store.Data.Words v)
  else ok x

/-- [seed_engine::firm::mirror::all_lowered]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.all_lowered_loop.body
  (low : Slice Bool) (m : Std.Usize)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (drawn : Slice (store.Data × store.Data)) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (store.Data ×
    store.Data)) × (alloc.vec.Vec store.Data)) ((alloc.vec.Vec store.Data) ×
    (Slice (store.Data × store.Data))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, drawn))
  | some i =>
    let ((d, d1), index_mut_back) ← Slice.index_mut_usize drawn i
    let (x, d2) := core.mem.replace d store.Data.None
    let b ← Slice.index_usize low i
    let (_, _, i1) ← Slice.index_usize wanted i
    let d3 ← firm.mirror.lowered x b m i1
    let out1 ← alloc.vec.Vec.push out d3
    let s := index_mut_back (d2, d1)
    ok (cont (iter1, s, out1))

/-- [seed_engine::firm::mirror::all_lowered]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.all_lowered_loop
  (iter : core.ops.range.Range Std.Usize)
  (drawn : Slice (store.Data × store.Data)) (low : Slice Bool) (m : Std.Usize)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × (Slice (store.Data × store.Data)))
  := do
  loop
    (fun (iter1, drawn1, out1) => firm.mirror.all_lowered_loop.body low m
      wanted iter1 drawn1 out1)
    (iter, drawn, out)

/-- [seed_engine::firm::mirror::all_lowered]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.all_lowered
  (drawn : Slice (store.Data × store.Data)) (low : Slice Bool) (m : Std.Usize)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec store.Data) × (Slice (store.Data × store.Data)))
  := do
  let i := Slice.len wanted
  let out := alloc.vec.Vec.with_capacity store.Data i
  let i1 := Slice.len drawn
  firm.mirror.all_lowered_loop { start := 0#usize, «end» := i1 } drawn low m
    wanted out

/-- [seed_engine::firm::mirror::write]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.write
  (held : store.Data) (x : Slice Std.U32) (first : Std.Usize)
  (count : Std.Usize) :
  Result store.Data
  := do
  let b ← store.Data.is_some held
  let held1 ←
    if b
    then ok held
    else
      do
      let b1 ← core.slice.Slice.is_empty x
      if b1
      then ok held
      else
        let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
        ok (store.Data.Residues v)
  match held1 with
  | store.Data.None => ok store.Data.None
  | store.Data.Words _ => ok held1
  | store.Data.Residues all =>
    let i := Slice.len x
    let i1 ← first + i
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) all { start := first, «end» := i1 }
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s x
    let all1 := index_mut_back s1
    ok (store.Data.Residues all1)
  | store.Data.K _ => ok held1
  | store.Data.F _ => ok held1
  | store.Data.Wide _ => ok held1
  | store.Data.L _ => ok held1
  | store.Data.Six _ => ok held1
  | store.Data.P _ => ok held1
  | store.Data.Large _ => ok held1

/-- [seed_engine::firm::mirror::joins]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.joins
  (wanted : Slice (Std.Usize × Std.Usize)) (i : Std.Usize)
  (runs : Slice (program.Wire × Std.Usize × Std.Usize)) :
  Result Bool
  := do
  let (w, _) ← Slice.index_usize wanted i
  let (_, lane) ← Slice.index_usize wanted i
  let i1 := Slice.len runs
  let last ← lift (core.num.Usize.wrapping_sub i1 1#usize)
  if i > 0#usize
  then
    let i2 ← i - 1#usize
    let (i3, _) ← Slice.index_usize wanted i2
    if i3 = w
    then
      let (_, i4, _) ← Slice.index_usize runs last
      let (_, _, i5) ← Slice.index_usize runs last
      let i6 ← i4 + i5
      let i7 ← i6 + 16#usize
      ok (lane < i7)
    else ok false
  else ok false

/-- [seed_engine::firm::mirror::lengthen]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.lengthen
  (run1 : (program.Wire × Std.Usize × Std.Usize)) (lane : Std.Usize) :
  Result (program.Wire × Std.Usize × Std.Usize)
  := do
  let i ← lane + 1#usize
  let (w, i1, _) := run1
  let i2 ← i - i1
  ok (w, i1, i2)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::holder]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.holder
  (plan : program.Plan) : Result firm.mirror.Mirror := do
  firm.mirror.Mirror.new plan false

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::serve]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.serve
  (self : firm.mirror.Mirror) (provers : Std.U32) :
  Result firm.mirror.Mirror
  := do
  let i ← lift (provers &&& self.plan.parties.preparers)
  let v ← alloc.vec.Vec.clear Global self.words
  ok { self with provers := i, words := v }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::plan]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.impl.plan
  (self : firm.mirror.Mirror) : Result program.Plan := do
  ok self.plan

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::given]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.given
  (self : firm.mirror.Mirror) (w : program.Wire) (ring : program.Ring) :
  Result Bool
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n.ring ring
  if b
  then
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    match n1.op with
    | program.Op.Drawn _ _ => ok false
    | program.Op.Second _ _ => ok false
    | program.Op.Low _ => ok false
    | program.Op.Sum _ _ => ok false
    | program.Op.Given => ok true
    | program.Op.OfSet _ => ok false
    | program.Op.Shown => ok false
    | program.Op.Xor _ _ => ok false
    | program.Op.Not _ => ok false
    | program.Op.And _ _ => ok false
    | program.Op.Flip _ _ => ok false
    | program.Op.Concat _ => ok false
    | program.Op.Pick _ _ => ok false
    | program.Op.Zero => ok false
  else ok false

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::give_bits]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.give_bits
  (self : firm.mirror.Mirror) (w : program.Wire)
  (planes : alloc.vec.Vec Std.U64) :
  Result firm.mirror.Mirror
  := do
  let s ← keys.Terms.small self.plan.terms
  let i ← program.Plan.count self.plan w
  let i1 ← core.num.Usize.div_ceil i 64#usize
  let len ← s.m * i1
  let b ← firm.mirror.Mirror.given self w program.Ring.Bit
  massert b
  let i2 := alloc.vec.Vec.len planes
  massert (i2 = len)
  let i3 ← program.Plan.count self.plan w
  let d ← firm.cleared planes i3
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back d
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::give_residues]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.give_residues
  (self : firm.mirror.Mirror) (w : program.Wire)
  (points : alloc.vec.Vec Std.U32) :
  Result firm.mirror.Mirror
  := do
  let b ← firm.mirror.Mirror.given self w program.Ring.Residue
  let given : Bool ←
    if b
    then ok true
    else firm.mirror.Mirror.given self w program.Ring.Short
  massert given
  let i := alloc.vec.Vec.len points
  let i1 ← program.Plan.count self.plan w
  massert (i = i1)
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let d ← store.Data.reduced (store.Data.Residues points) n.ring
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back d
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::give_wide]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.give_wide
  (self : firm.mirror.Mirror) (w : program.Wire)
  (planes : alloc.vec.Vec Std.U64) :
  Result firm.mirror.Mirror
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let s ← keys.Terms.small self.plan.terms
  let b : Bool ←
    match node.ring with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok false
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z _ =>
      match node.op with
      | program.Op.Drawn _ _ => ok false
      | program.Op.Second _ _ => ok false
      | program.Op.Low _ => ok false
      | program.Op.Sum _ _ => ok false
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok false
      | program.Op.Shown => ok false
      | program.Op.Xor _ _ => ok false
      | program.Op.Not _ => ok false
      | program.Op.And _ _ => ok false
      | program.Op.Flip _ _ => ok false
      | program.Op.Concat _ => ok false
      | program.Op.Pick _ _ => ok false
      | program.Op.Zero => ok false
    | program.Ring.L _ => ok false
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok false
    | program.Ring.Large6 => ok false
  massert b
  let i := alloc.vec.Vec.len planes
  let i1 ← s.m * node.count
  massert (i = i1)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back (store.Data.Wide planes)
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::wide]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.wide
  (self : firm.mirror.Mirror) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.point self.store w
  store.Data.wide d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::public_wide]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.public_wide
  (self : firm.mirror.Mirror) (p : program.Public) :
  Result (Slice Std.U64)
  := do
  let d ← store.Store.public self.store p
  store.Data.wide d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::mask]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.mask
  (self : firm.mirror.Mirror) (w : program.Wire) : Result program.Wire := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (Std.Usize × program.Wire))) self.shown w
  match o with
  | none => ok w
  | some p => let (_, mask) := p
              ok mask

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::under]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.under
  (self : firm.mirror.Mirror) (w : program.Wire) : Result program.Wire := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  match n.op with
  | program.Op.Drawn _ _ => ok w
  | program.Op.Second _ _ => ok w
  | program.Op.Low drawn => ok drawn
  | program.Op.Sum _ _ => ok w
  | program.Op.Given => ok w
  | program.Op.OfSet _ => ok w
  | program.Op.Shown => ok w
  | program.Op.Xor _ _ => ok w
  | program.Op.Not _ => ok w
  | program.Op.And _ _ => ok w
  | program.Op.Flip _ _ => ok w
  | program.Op.Concat _ => ok w
  | program.Op.Pick _ _ => ok w
  | program.Op.Zero => ok w

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::source]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.source
  (self : firm.mirror.Mirror) (names : Std.Usize)
  (t : (program.Wire × Std.Usize × Std.Usize)) :
  Result (Option ((program.Wire × Std.Usize × Std.Usize) × Bool))
  := do
  let (w, lane, count) := t
  let mask ← firm.mirror.Mirror.mask self w
  let under ← firm.mirror.Mirror.under self mask
  let o ← firm.probe.drawn_at self.plan under
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r, _) := val
    if self.shadow
    then ok none
    else
      let i ← lane + count
      let i1 ← program.Plan.count self.plan w
      if i > i1
      then ok none
      else
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Region) self.plan.regions r
        let (i2, _) := r1.name
        if i2 >= names
        then ok none
        else
          let b ←
            core.cmp.PartialEq.ne.trait_default
              program.Wire.Insts.CoreCmpPartialEqWire under mask
          ok (some ((under, lane, count), b))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((program.Wire × Std.Usize × Std.Usize) × Bool) residual

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::sources]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.Mirror.sources_loop.body
  (self : firm.mirror.Mirror) (names : Std.Usize)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  («from» : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (low : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × Std.Usize × Std.Usize)) × (alloc.vec.Vec Bool)) (Option
    ((alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) × (alloc.vec.Vec
    Bool))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some («from», low)))
  | some i =>
    let t ← Slice.index_usize wanted i
    let o1 ← firm.mirror.Mirror.source self names t
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (run1, bits) := val
      let from1 ← alloc.vec.Vec.push «from» run1
      let low1 ← alloc.vec.Vec.push low bits
      ok (cont (iter1, from1, low1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) ×
          (alloc.vec.Vec Bool)) residual
      ok (done o2)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::sources]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.Mirror.sources_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.mirror.Mirror)
  (names : Std.Usize) (wanted : Slice (program.Wire × Std.Usize × Std.Usize))
  («from» : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (low : alloc.vec.Vec Bool) :
  Result (Option ((alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec Bool)))
  := do
  loop
    (fun (iter1, from1, low1) => firm.mirror.Mirror.sources_loop.body self
      names wanted iter1 from1 low1)
    (iter, «from», low)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::sources]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.sources
  (self : firm.mirror.Mirror) (names : Std.Usize)
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) :
  Result (Option ((alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec Bool)))
  := do
  let i := Slice.len wanted
  firm.mirror.Mirror.sources_loop { start := 0#usize, «end» := i } self names
    wanted (alloc.vec.Vec.new (program.Wire × Std.Usize × Std.Usize))
    (alloc.vec.Vec.new Bool)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::runs]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.runs
  (self : firm.mirror.Mirror) (keys1 : keys.Keys)
  (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (program.Wire × Std.Usize × Std.Usize)) :
  Result (Option (alloc.vec.Vec store.Data))
  := do
  let i := Slice.len names
  let o ← firm.mirror.Mirror.sources self i wanted
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let («from», low) := val
    let s := alloc.vec.Vec.deref «from»
    let drawn ← firm.probe.lanes keys1 self.plan names s
    let (s1, _) ← lift (alloc.vec.Vec.deref_mut drawn)
    let s2 := alloc.vec.Vec.deref low
    let s3 ← keys.Terms.small self.plan.terms
    let (v, _) ← firm.mirror.all_lowered s1 s2 s3.m wanted
    ok (some v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec store.Data) residual

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::enter_bits]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.enter_bits
  (self : firm.mirror.Mirror) (w : program.Wire) (bits : alloc.vec.Vec Std.U64)
  :
  Result firm.mirror.Mirror
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let b : Bool ←
    match n.op with
    | program.Op.Drawn _ _ => ok false
    | program.Op.Second _ _ => ok false
    | program.Op.Low _ => ok false
    | program.Op.Sum _ _ => ok false
    | program.Op.Given => ok false
    | program.Op.OfSet _ => ok true
    | program.Op.Shown => ok false
    | program.Op.Xor _ _ => ok false
    | program.Op.Not _ => ok false
    | program.Op.And _ _ => ok false
    | program.Op.Flip _ _ => ok false
    | program.Op.Concat _ => ok false
    | program.Op.Pick _ _ => ok false
    | program.Op.Zero => ok false
  massert b
  let i := alloc.vec.Vec.len bits
  let i1 ← program.Plan.count self.plan w
  let i2 ← core.num.Usize.div_ceil i1 64#usize
  massert (i = i2)
  let i3 ← program.Plan.count self.plan w
  let d ← firm.cleared bits i3
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.values w
  let v := index_mut_back d
  ok { self with store := { self.store with values := v } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::apart]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.apart
  (self : firm.mirror.Mirror) : Result Std.Usize := do
  if self.shadow
  then ok 0#usize
  else let i := alloc.vec.Vec.len self.plan.publics
       i / 2#usize

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::give_public]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.give_public
  (self : firm.mirror.Mirror) (p : program.Public)
  (bits : alloc.vec.Vec Std.U64) :
  Result firm.mirror.Mirror
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq s.ring program.Ring.Bit
  massert b
  let i := alloc.vec.Vec.len bits
  let i1 ← core.num.Usize.div_ceil s1.count 64#usize
  massert (i = i1)
  let i2 ← firm.mirror.Mirror.apart self
  let «at» ← i2 + p
  let d ← firm.cleared bits s1.count
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.publics «at»
  let v := index_mut_back d
  ok { self with store := { self.store with publics := v } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::give_picks]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.give_picks
  (self : firm.mirror.Mirror) (p : program.Picks)
  (lanes1 : alloc.vec.Vec Std.U32) :
  Result firm.mirror.Mirror
  := do
  let i := alloc.vec.Vec.len lanes1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  massert (i = s.count)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.publics p
  let v := index_mut_back (store.Data.Residues lanes1)
  ok { self with store := { self.store with publics := v } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::point]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.point
  (self : firm.mirror.Mirror) (w : program.Wire) : Result store.Data := do
  store.Store.point self.store w

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::bits]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.bits
  (self : firm.mirror.Mirror) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.point self.store w
  store.Data.words d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::residues]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.residues
  (self : firm.mirror.Mirror) (w : program.Wire) : Result (Slice Std.U32) := do
  let d ← store.Store.point self.store w
  store.Data.residues d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::known_bits]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.known_bits
  (self : firm.mirror.Mirror) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.value self.store w
  store.Data.words d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::known_residues]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.known_residues
  (self : firm.mirror.Mirror) (w : program.Wire) : Result (Slice Std.U32) := do
  let d ← store.Store.value self.store w
  store.Data.residues d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::public_bits]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.public_bits
  (self : firm.mirror.Mirror) (p : program.Public) :
  Result (Slice Std.U64)
  := do
  let d ← store.Store.public self.store p
  store.Data.words d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::public_residues]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.public_residues
  (self : firm.mirror.Mirror) (p : program.Public) :
  Result (Slice Std.U32)
  := do
  let d ← store.Store.public self.store p
  store.Data.residues d

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::draws]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.draws
  (self : firm.mirror.Mirror) (w : program.Wire) : Result Bool := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let b : Bool ←
    match node.ring with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok true
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z _ => ok false
    | program.Ring.L _ => ok false
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok true
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok false
    | program.Ring.Large6 => ok false
  if b
  then
    match node.op with
    | program.Op.Drawn _ _ => ok true
    | program.Op.Second _ _ => ok false
    | program.Op.Low _ => ok false
    | program.Op.Sum _ _ => ok false
    | program.Op.Given => ok false
    | program.Op.OfSet _ => ok false
    | program.Op.Shown => ok false
    | program.Op.Xor _ _ => ok false
    | program.Op.Not _ => ok false
    | program.Op.And _ _ => ok false
    | program.Op.Flip _ _ => ok false
    | program.Op.Concat _ => ok false
    | program.Op.Pick _ _ => ok false
    | program.Op.Zero => ok false
  else ok false

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::cover]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.Mirror.cover_loop.body
  (p : program.Plan) (s : store.Store)
  (v : alloc.vec.Vec (Option (Std.Usize × program.Wire))) (b : Bool)
  (i : Std.U32)
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (wanted : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  («to» : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wire × Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize) × Bool)
    ((alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (runs, «to», good))
  | some i1 =>
    let (w, lane) ← Slice.index_usize wanted i1
    let «from» ←
      firm.mirror.Mirror.mask
        {
          plan := p,
          store := s,
          shown := v,
          shadow := b,
          provers := i,
          words := v1
        } w
    let b1 ←
      firm.mirror.Mirror.draws
        {
          plan := p,
          store := s,
          shown := v,
          shadow := b,
          provers := i,
          words := v1
        } «from»
    let s1 := alloc.vec.Vec.deref runs
    let b2 ← firm.mirror.joins wanted i1 s1
    if b2
    then
      let i2 := alloc.vec.Vec.len runs
      let last ← i2 - 1#usize
      let (t, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (program.Wire × Std.Usize × Std.Usize)) runs last
      let t1 ← firm.mirror.lengthen t lane
      let runs1 := index_mut_back t1
      ok (cont (iter1, runs1, «to», good && b1))
    else
      let runs1 ← alloc.vec.Vec.push runs («from», lane, 1#usize)
      let to1 ← alloc.vec.Vec.push «to» w
      ok (cont (iter1, runs1, to1, good && b1))

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::cover]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.Mirror.cover_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (v : alloc.vec.Vec (Option (Std.Usize × program.Wire))) (b : Bool)
  (i : Std.U32)
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec
  store.Data))) (wanted : Slice (Std.Usize × Std.Usize))
  (runs : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  («to» : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, runs1, to1, good1) => firm.mirror.Mirror.cover_loop.body p s v
      b i v1 wanted iter1 runs1 to1 good1)
    (iter, runs, «to», good)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::cover]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.cover
  (self : firm.mirror.Mirror) (wanted : Slice (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec Std.Usize) × Bool)
  := do
  let i := Slice.len wanted
  firm.mirror.Mirror.cover_loop { start := 0#usize, «end» := i } self.plan
    self.store self.shown self.shadow self.provers self.words wanted
    (alloc.vec.Vec.new (program.Wire × Std.Usize × Std.Usize))
    (alloc.vec.Vec.new Std.Usize) (¬ self.shadow)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::write]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.write
  (self : firm.mirror.Mirror) (w : Std.Usize) (first : Std.Usize)
  (drawn : (store.Data × store.Data)) :
  Result firm.mirror.Mirror
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let (d, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let (d1, d2) := drawn
  let s ← store.Data.residues d1
  let d3 ← firm.mirror.write d s first n.count
  let (d4, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.values w
  let s1 ← store.Data.residues d2
  let d5 ← firm.mirror.write d4 s1 first n.count
  let v := index_mut_back d3
  let v1 := index_mut_back1 d5
  ok { self with store := { self.store with points := v, values := v1 } }

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::write_all]: loop body 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.mirror.Mirror.write_all_loop.body
  (runs : Slice (program.Wire × Std.Usize × Std.Usize))
  («to» : Slice Std.Usize) (drawn : Slice (store.Data × store.Data))
  (iter : core.ops.range.Range Std.Usize) (self : firm.mirror.Mirror) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.mirror.Mirror)
    firm.mirror.Mirror)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let (_, i2, _) ← Slice.index_usize runs i
    let p ← Slice.index_usize drawn i
    let self1 ← firm.mirror.Mirror.write self i1 i2 p
    ok (cont (iter1, self1))

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::write_all]: loop 0:
    Source: 'seed-engine/src/firm/mirror.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.mirror.Mirror.write_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.mirror.Mirror)
  (runs : Slice (program.Wire × Std.Usize × Std.Usize))
  («to» : Slice Std.Usize) (drawn : Slice (store.Data × store.Data)) :
  Result firm.mirror.Mirror
  := do
  loop
    (fun (iter1, self1) => firm.mirror.Mirror.write_all_loop.body runs «to»
      drawn iter1 self1)
    (iter, self)

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::write_all]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.write_all
  (self : firm.mirror.Mirror)
  (runs : Slice (program.Wire × Std.Usize × Std.Usize))
  («to» : Slice Std.Usize) (drawn : Slice (store.Data × store.Data)) :
  Result firm.mirror.Mirror
  := do
  let i := Slice.len drawn
  firm.mirror.Mirror.write_all_loop { start := 0#usize, «end» := i } self runs
    «to» drawn

/-- [seed_engine::firm::mirror::{seed_engine::firm::mirror::Mirror}::probe]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.Mirror.probe
  (self : firm.mirror.Mirror) (keys1 : keys.Keys)
  (names : Slice (Array Std.U8 64#usize))
  (wanted : Slice (Std.Usize × Std.Usize)) :
  Result (Bool × firm.mirror.Mirror × (Slice (Std.Usize × Std.Usize)))
  := do
  let wanted1 ←
    core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize
      core.cmp.OrdUsize) wanted
  let (runs, «to», good) ← firm.mirror.Mirror.cover self wanted1
  if good
  then
    let s := alloc.vec.Vec.deref runs
    let drawn ← firm.probe.lanes keys1 self.plan names s
    let s1 := alloc.vec.Vec.deref runs
    let s2 := alloc.vec.Vec.deref «to»
    let s3 := alloc.vec.Vec.deref drawn
    let self1 ← firm.mirror.Mirror.write_all self s1 s2 s3
    ok (true, self1, wanted1)
  else ok (false, self, wanted1)

end seed_engine
